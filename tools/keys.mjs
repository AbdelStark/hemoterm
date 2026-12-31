#!/usr/bin/env node
import { readFileSync, writeFileSync } from "node:fs";
import { spawnSync } from "node:child_process";
import { dirname, join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const root = join(dirname(fileURLToPath(import.meta.url)), "..");
const target = join(root, "docs/keys.md");

export function generateKeys(base = root) {
  const run = spawnSync("blood", ["run", "hemoterm.cli.main"], {
    cwd: base,
    encoding: "utf8",
  });
  if (run.status !== 0) {
    throw new Error(run.stderr || run.stdout || "blood run hemoterm.cli.main failed");
  }
  return run.stdout;
}

export function checkKeys(base = root) {
  const generated = generateKeys(base);
  let current = "";
  try {
    current = readFileSync(join(base, "docs/keys.md"), "utf8");
  } catch {
    return ["docs/keys.md is missing"];
  }
  if (current !== generated) return ["docs/keys.md does not match the keymap and command tables"];
  return [];
}

if (import.meta.url === pathToFileURL(process.argv[1]).href) {
  try {
    if (process.argv.includes("--write")) {
      writeFileSync(target, generateKeys());
      console.log("keys: wrote docs/keys.md");
    } else {
      const found = checkKeys();
      for (const item of found) console.error(item);
      if (found.length > 0) process.exit(1);
      console.log("keys: ok");
    }
  } catch (error) {
    console.error(error.message);
    process.exit(1);
  }
}
