#!/usr/bin/env node
import { existsSync, mkdtempSync, readdirSync, readFileSync, rmSync } from "node:fs";
import { spawnSync } from "node:child_process";
import { tmpdir } from "node:os";
import { dirname, extname, join, relative, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const root = join(dirname(fileURLToPath(import.meta.url)), "..");

const invariantMilestone = {
  "INV-GRID": "M2",
  "INV-SAFE": "M2",
  "INV-MD": "M2",
  "INV-KEY": "M2",
  "INV-PAIR": "M4",
  "INV-HOLD": "M3",
  "INV-FIVE": "M3",
  "INV-BOUND": "M4",
  "INV-PREFIX": "M4",
  "INV-APPEND": "M3",
  "INV-PARENT": "M3",
  "INV-CHAIN": "M3",
  "INV-PATH": "M3",
  "INV-REPLAY": "M4",
  "INV-WEB": "M2",
};

const milestoneTag = {
  M1: "v0.1.0-alpha.1",
  M2: "v0.1.0-alpha.2",
  M3: "v0.1.0-alpha.3",
  M4: "v0.1.0-alpha.4",
  M5: "v0.1.0",
};

export function slug(heading) {
  return heading
    .trim()
    .toLowerCase()
    .replace(/<[^>]+>/g, "")
    .replace(/[^\p{L}\p{N}\- ]+/gu, "")
    .replace(/ /g, "-");
}

export function headings(src) {
  const found = [];
  const seen = new Map();
  let fence = false;
  for (const line of src.split("\n")) {
    if (line.startsWith("```")) {
      fence = !fence;
      continue;
    }
    if (fence) continue;
    const match = line.match(/^#{1,6} (.+)$/);
    if (!match) continue;
    const base = slug(match[1]);
    const count = seen.get(base) ?? 0;
    seen.set(base, count + 1);
    found.push(count === 0 ? base : `${base}-${count}`);
  }
  return found;
}

export function links(src) {
  const found = [];
  let fence = false;
  const lines = src.split("\n");
  for (let i = 0; i < lines.length; i += 1) {
    const line = lines[i];
    if (line.startsWith("```")) {
      fence = !fence;
      continue;
    }
    if (fence) continue;
    for (const match of line.matchAll(/!?\[[^\]]*\]\(([^)]+)\)/g)) {
      found.push({ href: match[1].trim(), line: i + 1 });
    }
  }
  return found;
}

export function openQuestions(src) {
  const found = [];
  for (const match of src.matchAll(/\*\*OPEN QUESTION ([^*]+)\*\*/g)) {
    found.push(match[1].replace(/:$/, "").trim());
  }
  return found;
}

export function parseOpenQuestion(text) {
  const match = text.match(/^(OQ-\d+) \(owner: ([^,]+), resolve in ([^)]+)\):/);
  if (!match) return null;
  return { id: match[1], owner: match[2].trim(), resolve: match[3].trim() };
}

export const communityFiles = [
  "CONTRIBUTING.md",
  "SECURITY.md",
  "CHANGELOG.md",
  "CODE_OF_CONDUCT.md",
  ".github/ISSUE_TEMPLATE/bug.md",
  ".github/ISSUE_TEMPLATE/feature.md",
];

function walkMarkdown(dir) {
  const files = [];
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    const path = join(dir, entry.name);
    if (entry.isDirectory()) files.push(...walkMarkdown(path));
    else if (entry.name.endsWith(".md")) files.push(path);
  }
  return files;
}

function existingMarkdown(path) {
  try {
    readFileSync(path);
    return [path];
  } catch {
    return [];
  }
}

export function markdownFiles(base) {
  const files = [join(base, "SPEC.md"), ...walkMarkdown(join(base, "docs"))];
  for (const name of communityFiles) files.push(...existingMarkdown(join(base, name)));
  const templates = join(base, ".github/ISSUE_TEMPLATE");
  if (existsSync(templates)) files.push(...walkMarkdown(templates));
  return [...new Set(files)];
}

export function checkCommunity(base = root) {
  const found = [];
  for (const name of communityFiles) {
    if (existingMarkdown(join(base, name)).length === 0) found.push(`${name}: missing`);
  }
  return found;
}

export function checkLinks(base = root) {
  const found = [];
  const files = markdownFiles(base);
  const cache = new Map();
  for (const file of files) {
    const src = readFileSync(file, "utf8");
    for (const item of links(src)) {
      const href = item.href.replace(/^<|>$/g, "");
      if (/^(https?:|mailto:)/.test(href)) continue;
      const [pathPart, anchor] = href.split("#");
      const target = pathPart === "" ? file : resolve(dirname(file), pathPart);
      const rel = relative(base, target);
      if (rel.startsWith("..")) {
        found.push(`${relative(base, file)}:${item.line}: link leaves the repository: ${href}`);
        continue;
      }
      try {
        readFileSync(target);
      } catch {
        found.push(`${relative(base, file)}:${item.line}: missing ${href}`);
        continue;
      }
      if (!anchor) continue;
      if (extname(target) !== ".md") {
        found.push(`${relative(base, file)}:${item.line}: anchor on a non-markdown file: ${href}`);
        continue;
      }
      if (!cache.has(target)) cache.set(target, headings(readFileSync(target, "utf8")));
      if (!cache.get(target).includes(anchor)) {
        found.push(`${relative(base, file)}:${item.line}: missing anchor ${href}`);
      }
    }
  }
  return found;
}

export function checkOpenQuestions(base = root) {
  const found = [];
  const spec = readFileSync(join(base, "SPEC.md"), "utf8");
  const listed = new Set([...spec.matchAll(/\| (OQ-\d+) \|/g)].map((match) => match[1]));
  const seen = new Set();
  for (const file of markdownFiles(base)) {
    const src = readFileSync(file, "utf8");
    for (const text of openQuestions(src)) {
      const parsed = parseOpenQuestion(`${text}:`);
      const where = relative(base, file);
      if (!parsed) {
        found.push(`${where}: open question needs an id, an owner and a resolution point`);
        continue;
      }
      if (!parsed.owner) found.push(`${where}: ${parsed.id} has no owner`);
      seen.add(parsed.id);
      if (!listed.has(parsed.id)) found.push(`${where}: ${parsed.id} is not listed in SPEC.md`);
    }
  }
  for (const id of listed) {
    if (!seen.has(id)) found.push(`SPEC.md: ${id} is listed but missing from the documents`);
  }
  return found;
}

export function closedMilestones(tags) {
  return Object.entries(milestoneTag)
    .filter(([, tag]) => tags.includes(tag))
    .map(([name]) => name);
}

function walkFiles(dir, acc = []) {
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    if (entry.name === ".git" || entry.name === ".lake" || entry.name === "node_modules") continue;
    const path = join(dir, entry.name);
    if (entry.isDirectory()) walkFiles(path, acc);
    else acc.push(path);
  }
  return acc;
}

export function checkInvariants(base = root, tags = []) {
  const found = [];
  const model = readFileSync(join(base, "docs/spec/03-data-model.md"), "utf8");
  const ids = [...model.matchAll(/\| (INV-[A-Z]+) \|/g)].map((match) => match[1]);
  const closed = new Set(closedMilestones(tags));
  const corpus = walkFiles(base)
    .filter((path) => /\.(blood|mjs|lean|md)$/.test(path))
    .map((path) => readFileSync(path, "utf8"))
    .join("\n");
  for (const id of ids) {
    const milestone = invariantMilestone[id];
    if (!milestone) {
      found.push(`docs/spec/03-data-model.md: ${id} has no milestone`);
      continue;
    }
    if (!closed.has(milestone)) continue;
    const hits = corpus.split(id).length - 1;
    if (hits < 2) found.push(`${id} is missing from tests after ${milestone} closed`);
  }
  return found;
}

export function checkInterfaces(base = root) {
  const found = [];
  const out = mkdtempSync(join(tmpdir(), "hemoterm-ifaces-"));
  rmSync(out, { recursive: true, force: true });
  const extracted = spawnSync("python3", [join(base, "docs/spec/evidence/interfaces.py"), out], {
    cwd: base,
    encoding: "utf8",
  });
  if (extracted.status !== 0) {
    found.push(extracted.stderr || extracted.stdout || "interfaces.py failed");
    rmSync(out, { recursive: true, force: true });
    return found;
  }
  const checked = spawnSync("blood", ["check"], { cwd: out, encoding: "utf8" });
  rmSync(out, { recursive: true, force: true });
  if (checked.status !== 0) {
    found.push(checked.stderr || checked.stdout || "interface type-check failed");
  }
  return found;
}

export function gitTags(base = root) {
  const run = spawnSync("git", ["tag", "--list"], { cwd: base, encoding: "utf8" });
  if (run.status !== 0) return [];
  return run.stdout.split("\n").filter(Boolean);
}

export function checkRepository(base = root) {
  return [
    ...checkCommunity(base),
    ...checkLinks(base),
    ...checkOpenQuestions(base),
    ...checkInvariants(base, gitTags(base)),
    ...checkInterfaces(base),
  ];
}

if (import.meta.url === pathToFileURL(process.argv[1]).href) {
  const found = checkRepository(process.argv[2] ? resolve(process.argv[2]) : root);
  for (const item of found) console.error(item);
  if (found.length > 0) process.exit(1);
  console.log("docs-check: ok");
}
