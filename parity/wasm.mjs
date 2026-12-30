#!/usr/bin/env node
import { spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

const root = new URL("..", import.meta.url);

export function gzip9Size(bytes) {
  const run = spawnSync("gzip", ["-9", "-c"], {
    input: bytes,
    maxBuffer: 32 * 1024 * 1024,
  });
  if (run.error) throw run.error;
  if (run.status !== 0) {
    throw new Error(run.stderr?.toString() || "gzip -9 failed");
  }
  return run.stdout.length;
}

export function readBudget(path = new URL("bench/budgets.json", root)) {
  const budget = JSON.parse(readFileSync(path, "utf8"));
  const limit = budget?.["hemoterm.wasm"]?.gzip9_bytes;
  if (!Number.isInteger(limit) || limit <= 0) {
    throw new Error("bench/budgets.json: hemoterm.wasm.gzip9_bytes must be a positive integer");
  }
  return limit;
}

export async function checkModule(bytes, limit) {
  const found = [];
  let module;
  try {
    module = await WebAssembly.compile(bytes);
  } catch (error) {
    return [`wasm: ${error.message}`];
  }
  const imports = WebAssembly.Module.imports(module);
  if (imports.length > 0) {
    const names = imports.map((item) => `${item.module}.${item.name}`).join(", ");
    found.push(`wasm: import section is not empty: ${names}`);
  }
  const size = gzip9Size(bytes);
  if (size > limit) {
    found.push(`wasm: gzip -9 size ${size} exceeds ${limit}`);
  }
  try {
    await WebAssembly.instantiate(module, {});
  } catch (error) {
    found.push(`wasm: instantiate with an empty import object failed: ${error.message}`);
  }
  return found;
}

export async function checkFile(file, limit = readBudget()) {
  return checkModule(readFileSync(file), limit);
}

if (import.meta.url === pathToFileURL(process.argv[1]).href) {
  const file = process.argv[2] ?? new URL("hemoterm.wasm", root).pathname;
  let found;
  try {
    found = await checkFile(file);
  } catch (error) {
    console.error(error.message);
    process.exit(1);
  }
  for (const item of found) console.error(item);
  if (found.length > 0) process.exit(1);
  console.log("wasm: ok");
}
