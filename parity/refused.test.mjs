import assert from "node:assert/strict";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { matchesCompilerText, runHarness } from "./refused.mjs";

function fixture(files) {
  const dir = mkdtempSync(join(tmpdir(), "hemoterm-refused-fixture-"));
  for (const [name, src] of Object.entries(files)) {
    writeFileSync(join(dir, name), src);
  }
  return dir;
}

const refusedStdout = `// expect: service_wiring
// at: ambient_stdout
namespace refused
pub fn ambient_stdout() { provide { std.sys.SystemStdio } { std.sys.Stdio.eprintln("x") } }
`;

const twinStdout = `namespace refused
pub fn ambient_stdout() { }
`;

test("compiler text matching stays in one function", () => {
  assert.equal(
    matchesCompilerText("rejected service_wiring: (refused.ambient_stdout)", "service_wiring", "ambient_stdout"),
    true,
  );
  assert.equal(
    matchesCompilerText("rejected service_wiring: (refused.ambient_stdout)", "linear_not_consumed", "ambient_stdout"),
    false,
  );
});

test("a case refused for another reason fails the harness", () => {
  const dir = fixture({
    "system_stdio.blood": refusedStdout.replace("service_wiring", "linear_not_consumed"),
    "system_stdio.ok.blood": twinStdout,
  });
  try {
    const errors = runHarness(".", dir);
    assert.equal(errors.some((line) => line.includes("linear_not_consumed")), true);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("a case that compiles fails the harness", () => {
  const dir = fixture({
    "compiles.blood": `// expect: service_wiring
// at: ready
namespace refused
pub fn ready() -> bool { true }
`,
    "compiles.ok.blood": `namespace refused
pub fn ready() -> bool { true }
`,
  });
  try {
    const errors = runHarness(".", dir);
    assert.equal(errors.some((line) => line.includes("compiled")), true);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("a missing twin fails the harness", () => {
  const dir = fixture({
    "system_stdio.blood": refusedStdout,
  });
  try {
    const errors = runHarness(".", dir);
    assert.equal(errors.some((line) => line.includes("missing twin")), true);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("the repository refused cases pass", () => {
  assert.deepEqual(runHarness(".", "parity/refused"), []);
});
