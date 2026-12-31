import assert from "node:assert/strict";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, test } from "node:test";
import { areaOf, areasOfChange, checkMutant, GATES, listMutants, runMutants } from "./mutants.mjs";

const root = new URL("..", import.meta.url).pathname;
const dir = mkdtempSync(join(tmpdir(), "hemoterm-mutants-fixture-"));
after(() => rmSync(dir, { recursive: true, force: true }));

// Changes the first line of tui.blood. git apply needs the lines after it.
function patch(name, line, changed) {
  const context = readFileSync(join(root, "tui/tui.blood"), "utf8").split("\n").slice(1, 4).map((next) => ` ${next}\n`).join("");
  const file = join(dir, `${name}.patch`);
  writeFileSync(file, `--- a/tui/tui.blood\n+++ b/tui/tui.blood\n@@ -1,4 +1,4 @@\n-${line}\n+${changed}\n${context}`);
  return { name, file, area: "tui" };
}

test("a patch belongs to the one area that it changes", () => {
  assert.equal(areaOf("--- a/tui/tui.blood\n+++ b/tui/tui.blood\n"), "tui");
  assert.equal(areaOf("+++ b/tui/tui.blood\n+++ b/tx/tx.blood\n"), null);
  assert.equal(areaOf("no patch"), null);
});

test("a change selects its own area, and a change to a gate selects all", () => {
  assert.deepEqual(areasOfChange(["tui/tui.blood", "README.md"]), ["tui"]);
  assert.deepEqual(areasOfChange(["docs/README.md"]), []);
  assert.deepEqual(areasOfChange(["parity/gen/gen.blood"]), Object.keys(GATES));
});

test("a harmless patch is not detected", () => {
  const mutant = patch("harmless", "namespace hemoterm.tui", "namespace hemoterm.tui // harmless");
  assert.deepEqual(checkMutant(root, mutant, GATES.tui), { error: "not detected" });
});

test("a patch that does not apply or compile is an error, not a detection", () => {
  const stale = patch("stale", "namespace hemoterm.gone", "namespace hemoterm.tui");
  assert.match(checkMutant(root, stale, GATES.tui).error, /no longer applies/);
  const broken = patch("broken", "namespace hemoterm.tui", "namespace hemoterm.tui !");
  assert.match(checkMutant(root, broken, GATES.tui).error, /does not compile/);
});

test("a patch outside every area is an error", () => {
  assert.match(runMutants(root, [{ name: "stray", file: "", area: null }], [])[0], /stray: must change one area/);
});

test("the repository has at least 10 mutants of the renderer", () => {
  assert.ok(listMutants(join(root, "parity/mutants")).filter((mutant) => mutant.area === "tui").length >= 10);
});
