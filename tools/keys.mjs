#!/usr/bin/env node
// Pages of docs/ that are generated from the code: keys.md and tools.md.
import { readFileSync, writeFileSync } from "node:fs";
import { spawnSync } from "node:child_process";
import { dirname, join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const root = join(dirname(fileURLToPath(import.meta.url)), "..");
const PAGES = ["keys", "tools"];

export function generatePage(name, base = root) {
  const run = spawnSync("blood", ["run", "hemoterm.termprobe.main", "--", "page", name], {
    cwd: base,
    encoding: "utf8",
  });
  if (run.status !== 0) {
    throw new Error(run.stderr || run.stdout || `the page ${name} could not be generated`);
  }
  return run.stdout;
}

export function checkPage(name, base = root) {
  const generated = generatePage(name, base);
  let current;
  try {
    current = readFileSync(join(base, `docs/${name}.md`), "utf8");
  } catch {
    return [`docs/${name}.md is missing`];
  }
  return current === generated ? [] : [`docs/${name}.md does not match the code; run node tools/keys.mjs --write`];
}

if (import.meta.url === pathToFileURL(process.argv[1]).href) {
  try {
    if (process.argv.includes("--write")) {
      for (const name of PAGES) writeFileSync(join(root, `docs/${name}.md`), generatePage(name));
      console.log("keys: wrote docs/keys.md and docs/tools.md");
    } else {
      const found = PAGES.flatMap((name) => checkPage(name));
      for (const item of found) console.error(item);
      if (found.length > 0) process.exit(1);
      console.log("keys: ok");
    }
  } catch (error) {
    console.error(error.message);
    process.exit(1);
  }
}
