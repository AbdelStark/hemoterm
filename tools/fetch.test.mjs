import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { existsSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

for (const [what, name] of [
  ["wrong", "blood-0.0.28-linux-x86_64.tar.gz"],
  ["unlisted", "other.tar.gz"],
]) {
  test(`refuses and removes a file with a ${what} checksum`, () => {
    const dir = mkdtempSync(join(tmpdir(), "fetch-"));
    try {
      writeFileSync(join(dir, name), "not the archive");
      const script = fileURLToPath(new URL("fetch.sh", import.meta.url));
      const run = spawnSync(script, [`https://example.invalid/${name}`, dir], { encoding: "utf8" });
      assert.equal(run.status, 1);
      assert.match(run.stderr, /checksum mismatch/);
      assert.equal(existsSync(join(dir, name)), false);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  });
}
