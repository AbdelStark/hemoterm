import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { test } from "node:test";
import { parseArgs } from "./run.mjs";

const root = new URL("..", import.meta.url).pathname;

function runParity(args) {
  return spawnSync("node", ["parity/run.mjs", ...args], { encoding: "utf8", cwd: root });
}

test("parseArgs reads kind, cases and seed", () => {
  assert.deepEqual(parseArgs(["--kind", "diff", "--cases", "8", "--seed", "9"]), {
    kind: "diff",
    cases: 8,
    seed: "9",
    plant: false,
  });
});

test("a planted wrong byte is reported at its cell", () => {
  const result = runParity(["--kind", "diff", "--cases", "8", "--seed", "1", "--plant-wrong-byte"]);
  assert.equal(result.status, 1);
  assert.match(result.stderr, /seed 1/);
  assert.match(result.stderr, /case 1/);
  assert.match(result.stderr, /first differing byte \d+/);
  assert.match(result.stderr, /cell \d+ \d+/);
  assert.match(result.stderr, /decoded operations /);
});

test("the printed seed repeats the failure", () => {
  const first = runParity(["--kind", "diff", "--cases", "8", "--seed", "1", "--plant-wrong-byte"]);
  assert.equal(first.status, 1);
  assert.match(first.stderr, /cell \d+ \d+/);
  const seed = first.stdout.match(/seed (\S+)/)[1];
  const second = runParity(["--kind", "diff", "--cases", "8", "--seed", seed, "--plant-wrong-byte"]);
  assert.equal(second.status, 1);
  assert.equal(second.stderr, first.stderr);
});
