import assert from "node:assert/strict";
import { test } from "node:test";
import { checkRepository, checkSource } from "./check.mjs";

test("a file with sorry fails the source check", () => {
  assert.equal(checkSource("Bad.lean", "theorem t : True := sorry\n").some((line) => line.includes("sorry")), true);
});

test("a file with native_decide fails the source check", () => {
  assert.equal(
    checkSource("Bad.lean", "theorem t : True := by native_decide\n").some((line) => line.includes("native_decide")),
    true,
  );
});

test("a forbidden word in a comment does not trigger", () => {
  assert.deepEqual(checkSource("Ok.lean", "-- sorry native_decide\ntheorem t : True := trivial\n"), []);
});

test("the repository currently passes", () => {
  assert.deepEqual(checkRepository("."), []);
});
