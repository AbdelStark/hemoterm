import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { readFileSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { auditNames, auditOutput, theoremNames } from "./audit.mjs";

const spec = dirname(fileURLToPath(import.meta.url));
const patch = join(spec, "Hemoterm/Proofs/Patch.lean");

function runAudit() {
  return spawnSync("node", ["audit.mjs"], { cwd: spec, encoding: "utf8" });
}

test("RFC-0014 theorem names are the named M1 theorems", () => {
  const rfc = readFileSync(join(spec, "..", "docs/rfcs/RFC-0014-lean-specification.md"), "utf8");
  assert.deepEqual(theoremNames(rfc), [
    "diff_sound",
    "diff_no_clear",
    "undo_roundtrip",
    "append_get",
    "append_path",
    "fork_path",
  ]);
});

test("the committed axiom list uses only allowed axioms", () => {
  const expected = readFileSync(join(spec, "axioms.txt"), "utf8");
  assert.deepEqual(auditOutput(expected, expected), []);
});

test("sorryAx in the audit output fails the comparison", () => {
  const expected = readFileSync(join(spec, "axioms.txt"), "utf8");
  const bad = expected.replace(
    "'Hemoterm.undo_roundtrip' depends on axioms: [propext, Quot.sound]",
    "'Hemoterm.undo_roundtrip' depends on axioms: [propext, sorryAx, Quot.sound]",
  );
  const found = auditOutput(bad, expected);
  assert.equal(found.some((line) => line.includes("sorryAx")), true);
});

test("a missing theorem name fails the audit", () => {
  const rfc = "theorem diff_sound\n";
  const found = auditNames(rfc, "#print axioms Hemoterm.diff_sound\n", new Set());
  assert.equal(found.some((line) => line.includes("missing theorem diff_sound")), true);
});

test("the repository currently passes the axiom audit", () => {
  const run = runAudit();
  assert.equal(run.status, 0, run.stderr);
});

test("a temporary sorry turns the audit red", () => {
  const original = readFileSync(patch, "utf8");
  const mutated = original.replace(
    /(theorem undo_roundtrip \(p : Patch\) \(s s' : FileState\) \(h : p\.apply s = some s'\) :\n    p\.inverse\.apply s' = some s := )by[\s\S]*?\nend Hemoterm/,
    "$1sorry\n\nend Hemoterm",
  );
  assert.notEqual(mutated, original);
  writeFileSync(patch, mutated);
  try {
    const run = runAudit();
    assert.notEqual(run.status, 0);
    assert.match(run.stderr, /sorryAx|does not match/);
  } finally {
    writeFileSync(patch, original);
    const rebuilt = spawnSync("lake", ["build"], { cwd: spec, encoding: "utf8" });
    assert.equal(rebuilt.status, 0, rebuilt.stderr);
  }
});
