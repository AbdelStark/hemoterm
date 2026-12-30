#!/usr/bin/env node
import { readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";

export const FORBIDDEN = [
  "sorry",
  "admit",
  "native_decide",
  "axiom",
  "unsafe",
  "implemented_by",
  "extern",
  "partial",
];

export function stripLean(src) {
  let out = "";
  let i = 0;
  let depth = 0;
  while (i < src.length) {
    if (depth > 0) {
      if (src.startsWith("/-", i)) {
        depth += 1;
        out += "  ";
        i += 2;
      } else if (src.startsWith("-/", i)) {
        depth -= 1;
        out += "  ";
        i += 2;
      } else {
        out += src[i] === "\n" ? "\n" : " ";
        i += 1;
      }
      continue;
    }
    if (src.startsWith("/-", i)) {
      depth = 1;
      out += "  ";
      i += 2;
      continue;
    }
    if (src.startsWith("--", i)) {
      const end = src.indexOf("\n", i);
      const stop = end < 0 ? src.length : end;
      out += " ".repeat(stop - i);
      i = stop;
      continue;
    }
    if (src[i] === '"') {
      out += " ";
      i += 1;
      while (i < src.length && src[i] !== '"') {
        if (src[i] === "\\") {
          out += "  ";
          i += 2;
        } else {
          out += src[i] === "\n" ? "\n" : " ";
          i += 1;
        }
      }
      if (i < src.length) {
        out += " ";
        i += 1;
      }
      continue;
    }
    out += src[i];
    i += 1;
  }
  return out;
}

export function checkSource(file, src) {
  const found = [];
  const text = stripLean(src);
  for (const word of FORBIDDEN) {
    const pattern = new RegExp(`\\b${word}\\b`, "g");
    for (const match of text.matchAll(pattern)) {
      const line = text.slice(0, match.index).split("\n").length;
      found.push(`${file}:${line}: forbidden ${word}`);
    }
  }
  return found;
}

function walkLean(dir) {
  const files = [];
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    if (entry.name === ".lake") continue;
    const path = join(dir, entry.name);
    if (entry.isDirectory()) files.push(...walkLean(path));
    else if (entry.name.endsWith(".lean")) files.push(path);
  }
  return files;
}

export function checkRepository(root) {
  const found = [];
  for (const path of walkLean(root)) {
    found.push(...checkSource(path, readFileSync(path, "utf8")));
  }
  return found;
}

if (import.meta.url === pathToFileURL(process.argv[1]).href) {
  const found = checkRepository(process.argv[2] ?? ".");
  for (const item of found) console.error(item);
  if (found.length > 0) process.exit(1);
  console.log("spec-check: ok");
}
