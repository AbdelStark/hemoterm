#!/usr/bin/env node
import { readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";

const dir = ".github/workflows";
const found = [];
for (const name of readdirSync(dir)) {
  if (!name.endsWith(".yml") && !name.endsWith(".yaml")) continue;
  const file = join(dir, name);
  const src = readFileSync(file, "utf8");
  if (!/permissions:\s*\n\s*contents:\s*read/.test(src)) {
    found.push(`${file}: permissions must set contents: read`);
  }
  if (/\bpull_request_target\b/.test(src)) {
    found.push(`${file}: pull_request_target is forbidden`);
  }
  for (const match of src.matchAll(/uses:\s*(\S+)/g)) {
    if (!/@[0-9a-f]{40}$/.test(match[1])) {
      found.push(`${file}: action is not pinned by commit hash: ${match[1]}`);
    }
  }
}
for (const item of found) console.error(item);
if (found.length > 0) process.exit(1);
console.log("workflow-lint: ok");
