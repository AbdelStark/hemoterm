#!/usr/bin/env node
import { readdirSync, readFileSync } from "node:fs";
import { spawnSync } from "node:child_process";
import { dirname, join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const spec = dirname(fileURLToPath(import.meta.url));
const root = join(spec, "..");
const allowed = new Set(["propext", "Classical.choice", "Quot.sound"]);

export function theoremNames(rfc) {
  return [...rfc.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map((match) => match[1]);
}

export function parseAxioms(output) {
  const found = [];
  for (const line of output.split("\n")) {
    const match = line.match(/^'([^']+)' depends on axioms: \[([^\]]*)\]$/);
    if (!match) continue;
    const axioms = match[2] === "" ? [] : match[2].split(", ");
    found.push({ name: match[1], axioms, line });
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

export function leanTheorems(dir) {
  const names = new Set();
  for (const path of walkLean(dir)) {
    const src = readFileSync(path, "utf8");
    for (const match of src.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)) {
      names.add(match[1]);
    }
  }
  return names;
}

export function auditNames(rfc, auditSrc, leanNames) {
  const found = [];
  const names = theoremNames(rfc);
  if (names.length === 0) found.push("RFC-0014 lists no theorems");
  for (const name of names) {
    if (!leanNames.has(name)) found.push(`missing theorem ${name}`);
    if (!auditSrc.includes(`#print axioms Hemoterm.${name}`)) {
      found.push(`Audit.lean does not print ${name}`);
    }
  }
  return found;
}

export function auditOutput(output, expected) {
  const found = [];
  const actual = output.replace(/\n$/, "");
  const want = expected.replace(/\n$/, "");
  if (actual !== want) found.push("axiom output does not match spec/axioms.txt");
  for (const item of parseAxioms(output)) {
    for (const axiom of item.axioms) {
      if (axiom === "sorryAx") found.push(`${item.name} depends on sorryAx`);
      else if (!allowed.has(axiom)) found.push(`${item.name} depends on ${axiom}`);
    }
  }
  return found;
}

export function runAudit() {
  const rfc = readFileSync(join(root, "docs/rfcs/RFC-0014-lean-specification.md"), "utf8");
  const auditSrc = readFileSync(join(spec, "Hemoterm/Audit.lean"), "utf8");
  const expected = readFileSync(join(spec, "axioms.txt"), "utf8");
  const found = auditNames(rfc, auditSrc, leanTheorems(spec));
  const built = spawnSync("lake", ["build", "Hemoterm.Audit"], {
    cwd: spec,
    encoding: "utf8",
  });
  if (built.status !== 0) {
    found.push(built.stderr || built.stdout || "lake build Hemoterm.Audit failed");
    return found;
  }
  const run = spawnSync("lake", ["env", "lean", "Hemoterm/Audit.lean"], {
    cwd: spec,
    encoding: "utf8",
  });
  if (run.status !== 0) {
    found.push(run.stderr || run.stdout || "lake env lean Hemoterm/Audit.lean failed");
    return found;
  }
  found.push(...auditOutput(run.stdout, expected));
  return found;
}

if (import.meta.url === pathToFileURL(process.argv[1]).href) {
  const found = runAudit();
  for (const item of found) console.error(item);
  if (found.length > 0) process.exit(1);
  console.log("spec-audit: ok");
}
