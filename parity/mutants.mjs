#!/usr/bin/env node
import { spawnSync } from "node:child_process";
import { cpSync, mkdtempSync, readdirSync, readFileSync, rmSync, symlinkSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

// The pull-request volume of each gate, from RFC-0015. The first red gate detects the mutant.
export const GATES = {
  tui: [
    ["node", "parity/run.mjs", "--kind", "golden"],
    ["node", "parity/run.mjs", "--kind", "diff", "--cases", "2000"],
    ["node", "parity/run.mjs", "--kind", "terminals", "--cases", "2000"],
    ["blood", "test", "hemoterm.tui"],
  ],
  tx: [
    ["node", "parity/run.mjs", "--kind", "patch", "--cases", "1000"],
    ["blood", "test", "hemoterm.parity", "-k", "crash"],
    ["blood", "test", "hemoterm.tx", "hemoterm.session"],
  ],
  session: [
    ["node", "parity/run.mjs", "--kind", "session", "--cases", "200"],
    ["blood", "test", "hemoterm.parity", "-k", "crash"],
    ["blood", "test", "hemoterm.session"],
  ],
};
// A change here can blind a gate, so it runs the mutants of every area.
const SHARED = ["parity", "spec", ".github"];

export function areaOf(patch) {
  const areas = new Set([...patch.matchAll(/^\+\+\+ b\/([^/\n]+)\//gm)].map((match) => match[1]));
  return areas.size === 1 ? [...areas][0] : null;
}

export function areasOfChange(files) {
  const areas = new Set(files.map((file) => file.split("/")[0]));
  return SHARED.some((area) => areas.has(area)) ? Object.keys(GATES) : Object.keys(GATES).filter((area) => areas.has(area));
}

export function listMutants(dir) {
  return readdirSync(dir)
    .filter((file) => file.endsWith(".patch"))
    .sort()
    .map((file) => ({ name: file.slice(0, -".patch".length), file: join(dir, file), area: areaOf(readFileSync(join(dir, file), "utf8")) }));
}

function run(cwd, [cmd, ...args]) {
  const result = spawnSync(cmd, args, { cwd, encoding: "utf8", timeout: 10 * 60 * 1000, maxBuffer: 64 * 1024 * 1024 });
  if (result.error) throw new Error(`${cmd} ${args.join(" ")}: ${result.error.message}`);
  return result;
}

function copyTree(repoRoot) {
  const list = run(repoRoot, ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"]);
  if (list.status !== 0) throw new Error(list.stderr);
  const dir = mkdtempSync(join(tmpdir(), "hemoterm-mutant-"));
  for (const file of list.stdout.split("\0")) {
    if (file && !file.startsWith("spec/")) cpSync(join(repoRoot, file), join(dir, file));
  }
  // Mutants never touch the specification. The link reuses its build.
  symlinkSync(join(repoRoot, "spec"), join(dir, "spec"));
  return dir;
}

function redGate(dir, gates) {
  return gates.find((gate) => run(dir, gate).status !== 0)?.join(" ") ?? null;
}

/** Returns the gate that detects the mutant, or an error. */
export function checkMutant(repoRoot, mutant, gates) {
  const dir = copyTree(repoRoot);
  try {
    const applied = run(dir, ["git", "apply", mutant.file]);
    if (applied.status !== 0) return { error: `no longer applies\n${applied.stderr.trim()}` };
    const check = run(dir, ["blood", "check"]);
    if (check.status !== 0) return { error: `does not compile\n${check.stdout}${check.stderr}` };
    const gate = redGate(dir, gates);
    return gate ? { gate } : { error: "not detected" };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

export function checkClean(repoRoot, gates) {
  const dir = copyTree(repoRoot);
  try {
    return redGate(dir, gates);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

export function runMutants(repoRoot, mutants, areas, log = console.log) {
  const errors = mutants.filter((mutant) => !GATES[mutant.area]).map((mutant) => `${mutant.name}: must change one area with gates`);
  for (const area of areas) {
    const chosen = mutants.filter((mutant) => mutant.area === area);
    if (chosen.length === 0) {
      errors.push(`${area}: no mutants`);
      continue;
    }
    // On a red tree every mutant would look detected.
    const red = checkClean(repoRoot, GATES[area]);
    if (red) {
      errors.push(`${area}: fails without a mutant: ${red}`);
      continue;
    }
    for (const mutant of chosen) {
      const found = checkMutant(repoRoot, mutant, GATES[area]);
      if (found.error) errors.push(`${mutant.name}: ${found.error}`);
      else log(`${mutant.name}: ${found.gate}`);
    }
  }
  return errors;
}

function main(argv) {
  const repoRoot = join(dirname(fileURLToPath(import.meta.url)), "..");
  const areas = new Set();
  const all = argv.length === 0;
  for (let i = 0; i < argv.length; i += 2) {
    const value = argv[i + 1];
    if (argv[i] === "--area" && GATES[value]) areas.add(value);
    else if (argv[i] === "--changed" && value) {
      const diff = run(repoRoot, ["git", "diff", "--name-only", `${value}...HEAD`]);
      if (diff.status !== 0) throw new Error(diff.stderr);
      for (const area of areasOfChange(diff.stdout.split("\n").filter(Boolean))) areas.add(area);
    } else {
      console.error(`usage: node parity/mutants.mjs [--area ${Object.keys(GATES).join("|")}]... [--changed BASE]`);
      return 2;
    }
  }
  const chosen = all ? Object.keys(GATES) : [...areas];
  const errors = runMutants(repoRoot, listMutants(join(repoRoot, "parity", "mutants")), chosen);
  for (const error of errors) console.error(error);
  if (errors.length > 0) return 1;
  console.log(`mutants: ok (${chosen.join(", ") || "no area changed"})`);
  return 0;
}

if (import.meta.url === pathToFileURL(process.argv[1]).href) process.exit(main(process.argv.slice(2)));
