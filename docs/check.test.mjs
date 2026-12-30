import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, relative } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { checkCommunity, checkLinks, checkOpenQuestions, markdownFiles, parseOpenQuestion } from "./check.mjs";

const docs = dirname(fileURLToPath(import.meta.url));

function fixture() {
  const dir = mkdtempSync(join(tmpdir(), "hemoterm-docs-"));
  mkdirSync(join(dir, "docs"));
  writeFileSync(
    join(dir, "SPEC.md"),
    "# Spec\n\n## Open questions\n\n| ID | Question | Owner | Resolve in |\n|---|---|---|---|\n| OQ-2 | glyphs | AbdelStark | M2 |\n",
  );
  writeFileSync(
    join(dir, "docs/ok.md"),
    "# Doc\n\n## Open Questions\n\nSee [spec](../SPEC.md#open-questions).\n\n- **OPEN QUESTION OQ-2 (owner: AbdelStark, resolve in the M2 terminal survey issue):** glyphs\n",
  );
  return dir;
}

test("a broken anchor fails", () => {
  const dir = fixture();
  writeFileSync(join(dir, "docs/ok.md"), "# Doc\n\nSee [spec](../SPEC.md#missing-heading).\n");
  const found = checkLinks(dir);
  assert.equal(found.some((line) => line.includes("missing anchor")), true);
});

test("an open question without owner fails", () => {
  const dir = fixture();
  writeFileSync(
    join(dir, "docs/ok.md"),
    "# Doc\n\n- **OPEN QUESTION OQ-2 (resolve in the M2 terminal survey issue):** glyphs\n",
  );
  assert.equal(parseOpenQuestion("OQ-2 (resolve in the M2 terminal survey issue):"), null);
  const found = checkOpenQuestions(dir);
  assert.equal(found.some((line) => line.includes("owner")), true);
});

test("a broken link in a community file fails", () => {
  const dir = fixture();
  writeFileSync(join(dir, "CONTRIBUTING.md"), "# Contributing\n\nSee [missing](NOPE.md).\n");
  const found = checkLinks(dir);
  assert.equal(found.some((line) => line.includes("CONTRIBUTING.md") && line.includes("missing")), true);
});

test("a missing community file fails", () => {
  const dir = fixture();
  const found = checkCommunity(dir);
  assert.equal(found.some((line) => line.includes("CONTRIBUTING.md") && line.includes("missing")), true);
});

test("the documentation check covers the community files", () => {
  const root = join(docs, "..");
  const files = markdownFiles(root).map((path) => relative(root, path));
  for (const name of [
    "CONTRIBUTING.md",
    "SECURITY.md",
    "CHANGELOG.md",
    "CODE_OF_CONDUCT.md",
    ".github/ISSUE_TEMPLATE/bug.md",
    ".github/ISSUE_TEMPLATE/feature.md",
  ]) {
    assert.equal(files.includes(name), true, name);
  }
});

test("the repository currently passes the documentation check", () => {
  const run = spawnSync("node", ["check.mjs"], { cwd: docs, encoding: "utf8" });
  assert.equal(run.status, 0, run.stderr);
});
