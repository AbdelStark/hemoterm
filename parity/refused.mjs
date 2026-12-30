#!/usr/bin/env node
import { cpSync, existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { spawnSync } from "node:child_process";

const CORE = ["tui", "tx", "session", "agent"];

export function matchesCompilerText(text, code, name) {
  if (typeof text !== "string" || !text.includes(code)) return false;
  const escaped = name.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  return new RegExp(`(^|[^A-Za-z0-9_])${escaped}([^A-Za-z0-9_]|$)`).test(text);
}

export function parseDirectives(src) {
  const lines = src.split("\n");
  const expect = /^\/\/ expect:\s*(\S+)\s*$/.exec(lines[0] ?? "");
  const at = /^\/\/ at:\s*(\S+)\s*$/.exec(lines[1] ?? "");
  if (!expect || !at) return null;
  return { expect: expect[1], at: at[1] };
}

function runBlood(cwd, args) {
  const result = spawnSync("blood", args, { cwd, encoding: "utf8" });
  if (result.error) {
    throw new Error(`blood ${args.join(" ")}: ${result.error.message}`);
  }
  return result;
}

function parseCheck(result) {
  try {
    return JSON.parse(result.stdout);
  } catch {
    return null;
  }
}

function prepareWorkspace(repoRoot, source) {
  const dir = mkdtempSync(join(tmpdir(), "hemoterm-refused-"));
  for (const pkg of CORE) {
    cpSync(join(repoRoot, pkg), join(dir, pkg), { recursive: true });
  }
  mkdirSync(join(dir, "refused"));
  writeFileSync(
    join(dir, "workspace.blood"),
    `Workspace {
    members: ["tui", "tx", "session", "agent", "refused"]
    toolchain: "0.0.28"
}
`,
  );
  writeFileSync(
    join(dir, "refused", "package.blood"),
    `Package {
    name: "hemoterm.refused"
    deps: [
        Dep { name: "hemoterm.tui" }
        Dep { name: "hemoterm.tx" }
        Dep { name: "hemoterm.session" }
        Dep { name: "hemoterm.agent" }
    ]
    caps: []
}
`,
  );
  writeFileSync(join(dir, "refused", "refused.blood"), source);
  const lock = runBlood(dir, ["pkg", "lock"]);
  if (lock.status !== 0) {
    rmSync(dir, { recursive: true, force: true });
    throw new Error(`blood pkg lock failed\n${lock.stdout}\n${lock.stderr}`);
  }
  return dir;
}

function checkWorkspace(dir) {
  const result = runBlood(dir, ["--json", "check", "--all-errors"]);
  return { result, payload: parseCheck(result) };
}

export function listCases(refusedDir) {
  const names = [];
  const twins = [];
  for (const file of readdirSync(refusedDir)) {
    if (file.endsWith(".ok.blood")) twins.push(file.slice(0, -".ok.blood".length));
    else if (file.endsWith(".blood")) names.push(file.slice(0, -".blood".length));
  }
  names.sort();
  twins.sort();
  return { names, twins };
}

export function checkCase(repoRoot, refusedDir, caseName) {
  const errors = [];
  const casePath = join(refusedDir, `${caseName}.blood`);
  const twinPath = join(refusedDir, `${caseName}.ok.blood`);
  const src = readFileSync(casePath, "utf8");
  const directives = parseDirectives(src);
  if (!directives) {
    errors.push(`${caseName}: missing // expect and // at directives`);
    return errors;
  }
  if (!existsSync(twinPath)) {
    errors.push(`${caseName}: missing twin ${caseName}.ok.blood`);
    return errors;
  }

  const dir = prepareWorkspace(repoRoot, src);
  try {
    const refused = checkWorkspace(dir);
    if (!refused.payload) {
      errors.push(`${caseName}: blood check did not return JSON\n${refused.result.stdout}\n${refused.result.stderr}`);
    } else if (refused.payload.ok !== false) {
      errors.push(`${caseName}: case compiled`);
    } else {
      const diagnostics = refused.payload.diagnostics ?? [];
      const matched = diagnostics.some((line) => matchesCompilerText(line, directives.expect, directives.at));
      if (!matched) {
        errors.push(`${caseName}: expected ${directives.expect} at ${directives.at}\n${diagnostics.join("\n")}`);
      }
    }

    writeFileSync(join(dir, "refused", "refused.blood"), readFileSync(twinPath, "utf8"));
    const twin = checkWorkspace(dir);
    if (!twin.payload || twin.payload.ok !== true) {
      errors.push(`${caseName}: twin did not compile\n${twin.result.stdout}\n${twin.result.stderr}`);
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
  return errors;
}

export function runHarness(repoRoot, refusedDir) {
  const errors = [];
  if (!existsSync(refusedDir)) {
    errors.push(`${refusedDir}: refused directory is missing`);
    return errors;
  }
  const { names, twins } = listCases(refusedDir);
  if (names.length === 0) errors.push(`${refusedDir}: no refused cases`);
  for (const twin of twins) {
    if (!names.includes(twin)) errors.push(`${twin}: twin without a refused case`);
  }
  for (const name of names) {
    try {
      errors.push(...checkCase(repoRoot, refusedDir, name));
    } catch (error) {
      errors.push(`${name}: ${error instanceof Error ? error.message : String(error)}`);
    }
  }
  return errors;
}

if (import.meta.url === pathToFileURL(process.argv[1]).href) {
  const here = dirname(fileURLToPath(import.meta.url));
  const repoRoot = process.argv[2] ?? join(here, "..");
  const refusedDir = process.argv[3] ?? join(repoRoot, "parity", "refused");
  const errors = runHarness(repoRoot, refusedDir);
  for (const item of errors) console.error(item);
  if (errors.length > 0) process.exit(1);
  console.log(`refused: ${listCases(refusedDir).names.length} cases`);
}
