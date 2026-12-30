import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
import { spawnSync } from "node:child_process";
import { test } from "node:test";
import { parseArgs } from "./run.mjs";

const root = new URL("..", import.meta.url).pathname;
const tuiPath = new URL("../tui/tui.blood", import.meta.url);

function runParity(args) {
  return spawnSync("node", ["parity/run.mjs", ...args], { encoding: "utf8", cwd: root });
}

let tuiLock = Promise.resolve();

function withTuiPatch(patch, body) {
  const run = tuiLock.then(() => {
    const original = readFileSync(tuiPath, "utf8");
    const next = patch(original);
    if (next === original) throw new Error("tui patch did not apply");
    writeFileSync(tuiPath, next);
    try {
      return body();
    } finally {
      writeFileSync(tuiPath, original);
    }
  });
  tuiLock = run.then(
    () => undefined,
    () => undefined,
  );
  return run;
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

test("removing the cursor-trust rule fails within 2,000 cases", async () => {
  const result = await withTuiPatch(
    (src) =>
      src.replace(
        `priv fn cursor_trust(mut pen: Pen, cols: u16, row: u16, col: u16, cell: Cell) {
    let next = col + cell_width(cell)
    if next >= cols || !stable_cell(cell) {
        pen.known = false
        pen.row = row
    } else {
        pen.known = true
        pen.row = row
        pen.col = next
    }
}`,
        `priv fn cursor_trust(mut pen: Pen, cols: u16, row: u16, col: u16, cell: Cell) {
    let next = col + cell_width(cell)
    pen.known = true
    pen.row = row
    pen.col = next
}`,
      ),
    () => runParity(["--kind", "terminals", "--cases", "2000", "--seed", "28"]),
  );
  assert.equal(result.status, 1);
  assert.match(result.stderr, /case \d+/);
  assert.match(result.stderr, /terminal /);
  assert.match(result.stderr, /cell \d+ \d+/);
});

test("removing the style reset fails", async () => {
  const result = await withTuiPatch(
    (src) => src.replace("    set_style(mut out, mut pen, default_style())\n    frame_cursor(mut out, mut pen, cursor)\n", "    frame_cursor(mut out, mut pen, cursor)\n"),
    () => runParity(["--kind", "terminals", "--cases", "2000", "--seed", "28"]),
  );
  assert.equal(result.status, 1);
  assert.match(result.stderr, /case \d+/);
  assert.match(result.stderr, /terminal /);
});
