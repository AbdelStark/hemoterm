#!/usr/bin/env node
import { createHash } from "node:crypto";
import { mkdirSync, readFileSync, writeFileSync, existsSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { spawnSync } from "node:child_process";

const VERSION = "18.0.0";
const BASE = `https://www.unicode.org/Public/${VERSION}/ucd`;
const FILES = {
  "EastAsianWidth.txt": {
    url: `${BASE}/EastAsianWidth.txt`,
    sha256: "a0cf29eacd00cfcaec4381c6b7c281685f18dbb4e7ff82b4076ccb342ca839aa",
  },
  "UnicodeData.txt": {
    url: `${BASE}/UnicodeData.txt`,
    sha256: "0736451de439ae7baf1425136617da495e09ee5afbe6e394374db7009ea08950",
  },
  "emoji-data.txt": {
    url: `${BASE}/emoji/emoji-data.txt`,
    sha256: "80d00f8e616a0ef27fd6b8de3b758c06383b5d917e2977709578e68baf733bf1",
  },
  "GraphemeBreakProperty.txt": {
    url: `${BASE}/auxiliary/GraphemeBreakProperty.txt`,
    sha256: "0839dcb79e4ac639ecd538b1abf7c9d22e3f9dd265b7e182d33627aa4d75b45a",
  },
  "DerivedCoreProperties.txt": {
    url: `${BASE}/DerivedCoreProperties.txt`,
    sha256: "09c928886a178fcafd93c29e4bd59073a058e5a100b716d425cb563ab50f68c9",
  },
  "HangulSyllableType.txt": {
    url: `${BASE}/HangulSyllableType.txt`,
    sha256: "0468ce5e735a6e3f0e9d12ec006410e86cedc515c34706704c756808a6cf740e",
  },
};

const here = dirname(fileURLToPath(import.meta.url));
const cache = join(here, ".ucd");

function hash(buf) {
  return createHash("sha256").update(buf).digest("hex");
}

function fetchFile(name) {
  mkdirSync(cache, { recursive: true });
  const path = join(cache, name);
  if (!existsSync(path)) {
    const run = spawnSync("curl", ["-fsSL", "--retry", "3", "-o", path, FILES[name].url], {
      encoding: "utf8",
    });
    if (run.status !== 0) {
      throw new Error(`download failed for ${name}: ${run.stderr}`);
    }
  }
  const buf = readFileSync(path);
  const got = hash(buf);
  if (got !== FILES[name].sha256) {
    throw new Error(`${name}: checksum mismatch: want ${FILES[name].sha256}, have ${got}`);
  }
  return buf.toString("utf8");
}

function parseRanges(text, pred) {
  const ranges = [];
  for (const raw of text.split("\n")) {
    const line = raw.split("#")[0].trim();
    if (!line) continue;
    const [left, right] = line.split(";").map((part) => part.trim());
    if (!pred(right ?? "")) continue;
    const [startText, endText] = left.split("..");
    const start = Number.parseInt(startText, 16);
    const end = endText ? Number.parseInt(endText, 16) : start;
    ranges.push([start, end]);
  }
  ranges.sort((a, b) => a[0] - b[0]);
  return ranges;
}

function inRanges(ranges, cp) {
  let lo = 0;
  let hi = ranges.length - 1;
  while (lo <= hi) {
    const mid = (lo + hi) >> 1;
    const [start, end] = ranges[mid];
    if (cp < start) hi = mid - 1;
    else if (cp > end) lo = mid + 1;
    else return true;
  }
  return false;
}

function parseEastAsian(text) {
  const wide = [];
  for (const raw of text.split("\n")) {
    const line = raw.split("#")[0].trim();
    if (!line) continue;
    const [left, prop] = line.split(";").map((part) => part.trim());
    if (prop !== "W" && prop !== "F") continue;
    const [startText, endText] = left.split("..");
    const start = Number.parseInt(startText, 16);
    const end = endText ? Number.parseInt(endText, 16) : start;
    wide.push([start, end]);
  }
  wide.sort((a, b) => a[0] - b[0]);
  return wide;
}

function parseGeneralCategory(text) {
  const gc = new Array(0x110000).fill("Cn");
  let first = null;
  for (const raw of text.split("\n")) {
    if (!raw) continue;
    const parts = raw.split(";");
    const cp = Number.parseInt(parts[0], 16);
    const name = parts[1];
    const category = parts[2];
    if (name.endsWith(", First>")) {
      first = { cp, category };
      continue;
    }
    if (name.endsWith(", Last>") && first) {
      for (let i = first.cp; i <= cp; i += 1) gc[i] = first.category;
      first = null;
      continue;
    }
    gc[cp] = category;
  }
  return gc;
}

function scalarWidth(cp, gc, wide, emoji, prepend, ignorables, hangul) {
  if (cp >= 0xd800 && cp <= 0xdfff) return 0;
  if (inRanges(hangul, cp)) return 0;
  const category = gc[cp];
  const hidden =
    category === "Mn" ||
    category === "Me" ||
    category === "Cc" ||
    category === "Cf" ||
    category === "Zl" ||
    category === "Zp" ||
    (category === "Cn" && inRanges(ignorables, cp));
  if (hidden) {
    if (cp === 0x00ad) return 1;
    if (inRanges(prepend, cp)) return 1;
    return 0;
  }
  if (inRanges(wide, cp) || inRanges(emoji, cp)) return 2;
  return 1;
}

function toRanges(widthOf) {
  const ranges = [];
  let start = 0;
  let current = widthOf(0);
  for (let cp = 1; cp <= 0x10ffff; cp += 1) {
    const width = widthOf(cp);
    if (width !== current) {
      ranges.push([start, cp - 1, current]);
      start = cp;
      current = width;
    }
  }
  ranges.push([start, 0x10ffff, current]);
  return ranges;
}

function hex(n) {
  return n.toString(16).toUpperCase().padStart(4, "0");
}

function writeRanges(path, header, ranges) {
  const lines = [header, ...ranges.map(([start, end, width]) => `${hex(start)}\t${hex(end)}\t${width}`)];
  writeFileSync(path, `${lines.join("\n")}\n`);
}

function writeFlagRanges(path, header, ranges) {
  const lines = [header, ...ranges.map(([start, end]) => `${hex(start)}\t${hex(end)}`)];
  writeFileSync(path, `${lines.join("\n")}\n`);
}

function writeClassRanges(path, header, ranges) {
  const lines = [header, ...ranges.map(([start, end, cls]) => `${hex(start)}\t${hex(end)}\t${cls}`)];
  writeFileSync(path, `${lines.join("\n")}\n`);
}

function parseClassRanges(text, classOf) {
  const ranges = [];
  for (const raw of text.split("\n")) {
    const line = raw.split("#")[0].trim();
    if (!line) continue;
    const parts = line.split(";").map((part) => part.trim());
    const cls = classOf(parts);
    if (cls === null) continue;
    const [startText, endText] = parts[0].split("..");
    const start = Number.parseInt(startText, 16);
    const end = endText ? Number.parseInt(endText, 16) : start;
    ranges.push([start, end, cls]);
  }
  ranges.sort((a, b) => a[0] - b[0]);
  return ranges;
}

const eastAsian = fetchFile("EastAsianWidth.txt");
const unicodeData = fetchFile("UnicodeData.txt");
const emojiData = fetchFile("emoji-data.txt");
const grapheme = fetchFile("GraphemeBreakProperty.txt");
const derived = fetchFile("DerivedCoreProperties.txt");
const hangulData = fetchFile("HangulSyllableType.txt");

const wide = parseEastAsian(eastAsian);
const gc = parseGeneralCategory(unicodeData);
const emoji = parseRanges(emojiData, (prop) => prop === "Emoji_Presentation");
const prepend = parseRanges(grapheme, (prop) => prop === "Prepend");
const pict = parseRanges(emojiData, (prop) => prop === "Extended_Pictographic");
const extend = parseRanges(grapheme, (prop) => prop === "Extend");
const ignorables = parseRanges(derived, (prop) => prop === "Default_Ignorable_Code_Point");
const hangul = parseRanges(hangulData, (prop) => prop === "V" || prop === "T");

const widths = toRanges((cp) => scalarWidth(cp, gc, wide, emoji, prepend, ignorables, hangul));
writeRanges(
  join(here, "width.tsv"),
  `# Unicode ${VERSION} scalar widths: start, end, width`,
  widths,
);
writeFlagRanges(
  join(here, "pict.tsv"),
  `# Unicode ${VERSION} Extended_Pictographic ranges`,
  pict,
);
writeFlagRanges(
  join(here, "prepend.tsv"),
  `# Unicode ${VERSION} Grapheme_Cluster_Break=Prepend ranges`,
  prepend,
);
writeFlagRanges(
  join(here, "extend.tsv"),
  `# Unicode ${VERSION} Grapheme_Cluster_Break=Extend ranges`,
  extend,
);

const gcbClass = {
  CR: 1,
  LF: 2,
  Control: 3,
  Extend: 4,
  ZWJ: 5,
  Regional_Indicator: 6,
  Prepend: 7,
  SpacingMark: 8,
  L: 9,
  V: 10,
  T: 11,
  LV: 12,
  LVT: 13,
};
writeClassRanges(
  join(here, "gcb.tsv"),
  `# Unicode ${VERSION} Grapheme_Cluster_Break ranges: start, end, class`,
  parseClassRanges(grapheme, (parts) => gcbClass[parts[1]] ?? null),
);

const incbClass = {
  Consonant: 1,
  Extend: 2,
  Linker: 3,
};
writeClassRanges(
  join(here, "incb.tsv"),
  `# Unicode ${VERSION} InCB ranges: start, end, class`,
  parseClassRanges(derived, (parts) =>
    parts[1] === "InCB" ? (incbClass[parts[2]] ?? null) : null,
  ),
);

const unicode = [
  `version ${VERSION}`,
  ...Object.entries(FILES).map(([name, spec]) => `${spec.sha256}  ${name}`),
  "",
].join("\n");
writeFileSync(join(here, "UNICODE"), unicode);
console.log(`wrote ${widths.length} width ranges`);
