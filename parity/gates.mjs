#!/usr/bin/env node
import { readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";

export const PACKAGES = {
  tui: { caps: [], ffi: null },
  tx: { caps: [], ffi: null },
  session: { caps: [], ffi: null },
  agent: { caps: [], ffi: null },
  host: {
    caps: [".Fs", ".Process", ".Tty", ".Stdio", ".Env", ".Clock", ".Net", ".Random", ".Scheduler"],
    ffi: ["getpid"],
  },
  cli: {
    caps: [".Fs", ".Process", ".Tty", ".Stdio", ".Env", ".Clock", ".Net", ".Random", ".Scheduler"],
    ffi: null,
  },
  web: { caps: [], ffi: ["ht_*"] },
  parity: { caps: [".Fs", ".Stdio"], ffi: null },
  bench: { caps: [".Fs", ".Stdio", ".Env"], ffi: null },
};

const CORE_EMPTY_CAPS = Object.entries(PACKAGES)
  .filter(([, spec]) => spec.caps.length === 0)
  .map(([name]) => name);

export function strip(src) {
  let out = "";
  let i = 0;
  const open = [];
  const keep = (n) => {
    out += src.slice(i, i + n);
    i += n;
  };
  const blank = (n) => {
    out += src.slice(i, i + n).replace(/[^\n]/g, " ");
    i += n;
  };
  while (i < src.length) {
    const top = open.at(-1);
    if (typeof top === "string") {
      if (src[i] === "\\") blank(2);
      else if (src.startsWith("${", i)) {
        open.push(0);
        keep(2);
      } else if (src.startsWith(top, i)) {
        open.pop();
        blank(top.length);
      } else blank(1);
      continue;
    }
    const raw = /^r(#*)"/.exec(src.slice(i, i + 16));
    if (raw && !/\w/.test(src[i - 1] ?? "")) {
      const end = src.indexOf(`"${raw[1]}`, i + raw[0].length);
      blank((end < 0 ? src.length : end + 1 + raw[1].length) - i);
    } else if (src.startsWith("//", i)) {
      const end = src.indexOf("\n", i);
      blank((end < 0 ? src.length : end) - i);
    } else if (src[i] === "'") {
      const end = src.indexOf("'", i + (src[i + 1] === "\\" ? 3 : 2));
      blank((end < 0 ? src.length : end + 1) - i);
    } else if (src[i] === '"') {
      const quote = src.startsWith('"""', i) ? '"""' : '"';
      open.push(quote);
      blank(quote.length);
    } else {
      if (open.length > 0 && src[i] === "{") open[open.length - 1] += 1;
      if (open.length > 0 && src[i] === "}") {
        if (top === 0) open.pop();
        else open[open.length - 1] -= 1;
      }
      keep(1);
    }
  }
  return out;
}

function scan(text, pattern, file, gate, message, found) {
  for (const match of text.matchAll(pattern)) {
    const line = text.slice(0, match.index).split("\n").length;
    found.push(`${file}:${line}: ${gate}: ${message}: ${match[0].trim()}`);
  }
}

const FIVE = new Set(["LlmStream", "ToolExec", "hemoterm.session.SessionLog", "Approval", "Render"]);

// INV-FIVE. A layer may need more: it is below the five services.
function checkFive(file, text) {
  const found = [];
  for (const match of text.matchAll(/\bfn\b[^{}]*?(?:\bfails\s*\{[^}]*\}\s*)?\bneeds\s*\{([^}]*)\}/g)) {
    for (const name of match[1].split(",").map((part) => part.trim()).filter(Boolean)) {
      if (!FIVE.has(name)) found.push(`${file}: INV-FIVE: a function needs ${name}`);
    }
  }
  return found;
}

export function checkSource(pkg, file, src) {
  const found = [];
  if (!CORE_EMPTY_CAPS.includes(pkg) || file.endsWith("_tests.blood")) return found;
  const text = strip(src);
  scan(text, /\bstd\.Unsafe\b/g, file, "G-UNSAFE", "std.Unsafe", found);
  scan(text, /\bextern\s+service\b/g, file, "G-UNSAFE", "extern service", found);
  scan(text, /@c_fn\b/g, file, "G-UNSAFE", "@c_fn", found);
  if (pkg !== "web") scan(text, /@export\b/g, file, "G-UNSAFE", "@export outside web/", found);
  scan(text, /\bstd\.(sys|os|perf|tasks)\./g, file, "G-AMBIENT", "ambient host access", found);
  scan(text, /\bdbg\s*\(/g, file, "G-AMBIENT", "dbg(", found);
  for (const line of text.split("\n")) {
    const trimmed = line.trim();
    if (!trimmed || trimmed.startsWith("namespace ") || trimmed.startsWith("test ")) continue;
    if (/^(pub|priv)\b/.test(trimmed)) continue;
    if (/^(@\w+(\([^)]*\))?\s*)*(fn|struct|enum|const|service|layer|linear)\b/.test(trimmed)) {
      found.push(`${file}: G-VIS: item with neither pub nor priv: ${trimmed}`);
    }
  }
  if (pkg === "agent") found.push(...checkFive(file, text));
  scan(text, /\b(Map|Set)\b[\s\S]{0,80}\.(entries|keys_view|items_view)\s*\(/g, file, "G-MAP", "Map or Set iteration", found);
  scan(text, /\bfor\b[\s\S]{0,40}\bin\b[\s\S]{0,40}\b(Map|Set)\b/g, file, "G-MAP", "Map or Set iteration", found);
  return found;
}

function stripComments(src) {
  return src.replace(/\/\/.*$/gm, "");
}

export function checkManifest(pkg, file, src) {
  const spec = PACKAGES[pkg];
  const found = [];
  if (!spec) {
    found.push(`${file}: G-CAPS: package ${pkg} is not in the RFC-0001 table`);
    return found;
  }
  const text = stripComments(src);
  const capsMatches = [...text.matchAll(/caps\s*:\s*\[([^\]]*)\]/g)];
  const caps = capsMatches.length === 0
    ? []
    : capsMatches.at(-1)[1].split(",").map((part) => part.trim()).filter(Boolean);
  if (caps.join(",") !== spec.caps.join(",")) {
    found.push(`${file}: G-CAPS: caps ${JSON.stringify(caps)} differ from ${JSON.stringify(spec.caps)}`);
  }
  const ffiMatch = text.match(/ffi\s*:\s*Ffi\s*\{\s*symbols\s*:\s*\[([^\]]*)\]/);
  const ffi = ffiMatch
    ? ffiMatch[1]
        .split(",")
        .map((part) => part.trim().replace(/^"|"$/g, ""))
        .filter(Boolean)
    : null;
  const expected = spec.ffi;
  if ((expected === null) !== (ffi === null) || (expected && ffi && expected.join(",") !== ffi.join(","))) {
    found.push(`${file}: G-CAPS: ffi ${JSON.stringify(ffi)} differs from ${JSON.stringify(expected)}`);
  }
  return found;
}

export function checkLock(file, src) {
  const found = [];
  if (/\bffi\b/.test(src)) found.push(`${file}: G-CAPS: lockfile records ffi`);
  return found;
}

function walkBlood(dir) {
  const files = [];
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    const path = join(dir, entry.name);
    if (entry.isDirectory()) files.push(...walkBlood(path));
    else if (entry.name.endsWith(".blood")) files.push(path);
  }
  return files;
}

export function checkRepository(root) {
  const found = [];
  for (const pkg of Object.keys(PACKAGES)) {
    const dir = join(root, pkg);
    const manifest = join(dir, "package.blood");
    found.push(...checkManifest(pkg, `${pkg}/package.blood`, readFileSync(manifest, "utf8")));
    for (const path of walkBlood(dir)) {
      if (path.endsWith("package.blood")) continue;
      const rel = path.slice(root.length + 1);
      found.push(...checkSource(pkg, rel, readFileSync(path, "utf8")));
    }
  }
  found.push(...checkLock("package.lock", readFileSync(join(root, "package.lock"), "utf8")));
  return found;
}

if (import.meta.url === pathToFileURL(process.argv[1]).href) {
  const found = checkRepository(process.argv[2] ?? ".");
  for (const item of found) console.error(item);
  if (found.length > 0) process.exit(1);
  console.log("gates: ok");
}
