#!/usr/bin/env node
import { existsSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";

export function checkLicense(base = ".") {
  if (!existsSync(join(base, "LICENSE"))) return ["LICENSE is missing"];
  return [];
}

if (import.meta.url === pathToFileURL(process.argv[1]).href) {
  const found = checkLicense(process.argv[2] ?? ".");
  for (const item of found) console.error(item);
  if (found.length > 0) process.exit(1);
  console.log("license: ok");
}
