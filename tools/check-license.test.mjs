import assert from "node:assert/strict";
import { mkdtempSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { checkLicense } from "./check-license.mjs";

test("a missing LICENSE fails", () => {
  const dir = mkdtempSync(join(tmpdir(), "hemoterm-license-"));
  assert.deepEqual(checkLicense(dir), ["LICENSE is missing"]);
});

test("the repository has LICENSE", () => {
  assert.deepEqual(checkLicense("."), []);
});
