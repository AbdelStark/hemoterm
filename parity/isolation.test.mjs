import assert from "node:assert/strict";
import { test } from "node:test";
import { checkIsolation, classify, implementationPaths, oraclePaths } from "./isolation.mjs";

test("path lists equal RFC-0015", () => {
  assert.deepEqual(oraclePaths, ["spec/**", "parity/golden/**", "parity/vectors/**", "docs/rfcs/**"]);
  assert.deepEqual(implementationPaths, [
    "tui/**",
    "tx/**",
    "session/**",
    "agent/**",
    "ext/**",
    "web/**",
    "host/**",
  ]);
});

test("oracle only passes", () => {
  assert.deepEqual(checkIsolation(["spec/Hemoterm.lean", "docs/rfcs/RFC-0015-parity-and-change-isolation.md"]), []);
});

test("implementation only passes", () => {
  assert.deepEqual(checkIsolation(["tui/src/grid.blood", "host/src/tty.blood"]), []);
});

test("both without the label fails", () => {
  const found = checkIsolation(["spec/Hemoterm.lean", "tui/src/grid.blood"]);
  assert.equal(found.some((line) => line.includes("both")), true);
});

test("both with the label passes when the RFC sentence is named", () => {
  assert.deepEqual(
    checkIsolation(
      ["spec/Hemoterm.lean", "tui/src/grid.blood"],
      ["spec-change"],
      "Changes the RFC-0015 sentence that a pull request may not touch both kinds of path.",
    ),
    [],
  );
});

test("both with the label fails without an RFC sentence", () => {
  const found = checkIsolation(["parity/golden/diff.jsonl", "web/src/main.blood"], ["spec-change"], "mixed change");
  assert.equal(found.some((line) => line.includes("RFC")), true);
});

test("unrelated paths are neither oracle nor implementation", () => {
  assert.equal(classify("CONTRIBUTING.md"), null);
  assert.equal(classify("parity/isolation.mjs"), null);
  assert.deepEqual(checkIsolation(["CONTRIBUTING.md", "parity/pending.txt"]), []);
});
