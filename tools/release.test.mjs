import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import {
  buildRelease,
  changelogHasVersion,
  changelogSection,
  checkRelease,
  expectedFiles,
  isPrerelease,
  readVersion,
} from "./release.mjs";

const script = fileURLToPath(new URL("release.mjs", import.meta.url));

function writeFixture(dir, options = {}) {
  const version = options.version ?? "0.1.0-alpha.1";
  mkdirSync(join(dir, "spec"), { recursive: true });
  mkdirSync(join(dir, "parity/golden"), { recursive: true });
  mkdirSync(join(dir, "docs/spec"), { recursive: true });
  mkdirSync(join(dir, "docs/rfcs"), { recursive: true });
  writeFileSync(join(dir, "spec/Hemoterm.lean"), "-- fixture\n");
  writeFileSync(join(dir, "parity/golden/width.json"), "{}\n");
  writeFileSync(join(dir, "docs/spec/00-overview.md"), "# Overview\n");
  writeFileSync(join(dir, "docs/rfcs/RFC-0019-ci-and-release.md"), "# RFC-0019\n");
  writeFileSync(join(dir, "VERSION"), `${version}\n`);
  writeFileSync(join(dir, "NOTICE"), "notice\n");
  writeFileSync(join(dir, "SPEC.md"), "# Spec\n");
  writeFileSync(join(dir, "parity/pending.txt"), options.pending ?? "");
  if (options.license !== false) writeFileSync(join(dir, "LICENSE"), "Apache License\n");
  const changelog =
    options.changelog ??
    `# Changelog\n\n## [${version}] - 2026-12-30\n\n### Added\n\n- Specification archive.\n`;
  writeFileSync(join(dir, "CHANGELOG.md"), changelog);
}

test("a missing changelog entry stops the release", () => {
  const dir = mkdtempSync(join(tmpdir(), "hemoterm-release-"));
  writeFixture(dir, { changelog: "# Changelog\n\n## Unreleased\n\n### Added\n\n- Work.\n" });
  assert.deepEqual(checkRelease(dir), ["CHANGELOG.md has no section for 0.1.0-alpha.1"]);
  const run = spawnSync(process.execPath, [script, "--base", dir, "--out", join(dir, "out"), "--dry-run"], {
    encoding: "utf8",
  });
  assert.equal(run.status, 1);
  assert.match(run.stderr, /CHANGELOG.md has no section for 0.1.0-alpha.1/);
});

test("a dry run lists the expected files", () => {
  const dir = mkdtempSync(join(tmpdir(), "hemoterm-release-"));
  writeFixture(dir);
  const out = join(dir, "out");
  const run = spawnSync(process.execPath, [script, "--base", dir, "--out", out, "--dry-run"], {
    encoding: "utf8",
  });
  assert.equal(run.status, 0, run.stderr);
  assert.equal(run.stdout, "hemoterm-spec-0.1.0-alpha.1.tar.gz\nSHA256SUMS\ndry-run: not publishing\n");
  const sums = readFileSync(join(out, "SHA256SUMS"), "utf8");
  assert.match(sums, /^[0-9a-f]{64}  hemoterm-spec-0.1.0-alpha.1.tar.gz\n$/);
});

test("a missing LICENSE fails", () => {
  const dir = mkdtempSync(join(tmpdir(), "hemoterm-release-"));
  writeFixture(dir, { license: false });
  assert.deepEqual(checkRelease(dir), ["LICENSE is missing"]);
});

test("a nonempty pending list fails", () => {
  const dir = mkdtempSync(join(tmpdir(), "hemoterm-release-"));
  writeFixture(dir, { pending: "width\n" });
  assert.deepEqual(checkRelease(dir), ["parity/pending.txt is not empty"]);
});

test("a tag that does not match VERSION fails", () => {
  const dir = mkdtempSync(join(tmpdir(), "hemoterm-release-"));
  writeFixture(dir);
  assert.deepEqual(checkRelease(dir, "0.1.0-alpha.1", "v0.1.0-alpha.2"), [
    "tag v0.1.0-alpha.2 does not match VERSION 0.1.0-alpha.1",
  ]);
});

test("changelog helpers read the version section", () => {
  const src = "# Changelog\n\n## Unreleased\n\n## [0.1.0-alpha.1] - 2026-12-30\n\n### Added\n\n- Archive.\n\n## [0.1.0-alpha.0] - 2026-12-01\n\n- Old.\n";
  assert.equal(changelogHasVersion(src, "0.1.0-alpha.1"), true);
  assert.equal(changelogHasVersion(src, "0.1.0"), false);
  assert.equal(
    changelogSection(src, "0.1.0-alpha.1"),
    "## [0.1.0-alpha.1] - 2026-12-30\n\n### Added\n\n- Archive.\n",
  );
  assert.equal(isPrerelease("0.1.0-alpha.1"), true);
  assert.equal(isPrerelease("0.1.0"), false);
  assert.deepEqual(expectedFiles("0.1.0-alpha.1"), [
    "hemoterm-spec-0.1.0-alpha.1.tar.gz",
    "SHA256SUMS",
  ]);
});

test("the repository dry run lists the expected files", () => {
  const version = readVersion(".");
  const out = mkdtempSync(join(tmpdir(), "hemoterm-release-repo-"));
  const files = buildRelease(".", out, version);
  assert.deepEqual(files, expectedFiles(version));
  assert.deepEqual(checkRelease("."), []);
  const listed = spawnSync("tar", ["-tzf", join(out, files[0])], { encoding: "utf8" });
  assert.equal(listed.status, 0, listed.stderr);
  assert.equal(listed.stdout.includes("spec/data/.ucd/"), false);
  assert.equal(listed.stdout.includes("spec/.lake/"), false);
  assert.equal(listed.stdout.includes("LICENSE"), true);
  assert.equal(listed.stdout.includes("VERSION"), true);
});
