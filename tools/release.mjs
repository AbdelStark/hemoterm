#!/usr/bin/env node
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { spawnSync } from "node:child_process";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { checkLicense } from "./check-license.mjs";

export const archiveRoots = [
  "spec",
  "parity/golden",
  "docs/spec",
  "docs/rfcs",
  "LICENSE",
  "NOTICE",
  "CHANGELOG.md",
  "SPEC.md",
  "VERSION",
];

export function readVersion(base = ".") {
  const path = join(base, "VERSION");
  if (!existsSync(path)) return null;
  const version = readFileSync(path, "utf8").trim();
  return version === "" ? null : version;
}

export function changelogHasVersion(src, version) {
  const escaped = version.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  return new RegExp(`^## \\[?${escaped}\\]?(\\s|$)`, "m").test(src);
}

export function changelogSection(src, version) {
  const escaped = version.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  const start = src.search(new RegExp(`^## \\[?${escaped}\\]?(\\s|$)`, "m"));
  if (start < 0) return "";
  const rest = src.slice(start);
  const next = rest.slice(1).search(/^## /m);
  return (next < 0 ? rest : rest.slice(0, next + 1)).trim() + "\n";
}

export function expectedFiles(version) {
  return [`hemoterm-spec-${version}.tar.gz`, "SHA256SUMS"];
}

export function isPrerelease(version) {
  return version.includes("-");
}

export function checkRelease(base = ".", version = readVersion(base), tag = "") {
  const found = [...checkLicense(base)];
  if (!version) found.push("VERSION is missing");
  const pendingPath = join(base, "parity/pending.txt");
  if (!existsSync(pendingPath)) found.push("parity/pending.txt is missing");
  else if (readFileSync(pendingPath, "utf8").trim() !== "") {
    found.push("parity/pending.txt is not empty");
  }
  const changelogPath = join(base, "CHANGELOG.md");
  if (!existsSync(changelogPath)) found.push("CHANGELOG.md is missing");
  else if (version && !changelogHasVersion(readFileSync(changelogPath, "utf8"), version)) {
    found.push(`CHANGELOG.md has no section for ${version}`);
  }
  if (tag && version && tag !== `v${version}`) {
    found.push(`tag ${tag} does not match VERSION ${version}`);
  }
  for (const name of archiveRoots) {
    if (name === "LICENSE") continue;
    if (!existsSync(join(base, name))) found.push(`${name} is missing`);
  }
  return found;
}

export function archiveMembers(base) {
  const git = spawnSync("git", ["ls-files", "-z", "--", ...archiveRoots], {
    cwd: base,
    encoding: "buffer",
  });
  if (git.status === 0) {
    const files = git.stdout.toString("utf8").split("\0").filter(Boolean);
    if (files.length > 0) return files;
  }
  return archiveRoots;
}

export function buildRelease(base, outDir, version) {
  mkdirSync(outDir, { recursive: true });
  const archive = `hemoterm-spec-${version}.tar.gz`;
  const archivePath = resolve(outDir, archive);
  const tar = spawnSync(
    "tar",
    ["-czf", archivePath, "--exclude", "spec/.lake", "--exclude", "spec/data/.ucd", ...archiveMembers(base)],
    { cwd: base, encoding: "utf8" },
  );
  if (tar.status !== 0) {
    throw new Error(tar.stderr.trim() || "tar failed");
  }
  const hash = createHash("sha256").update(readFileSync(archivePath)).digest("hex");
  writeFileSync(join(outDir, "SHA256SUMS"), `${hash}  ${archive}\n`);
  return expectedFiles(version);
}

function parseArgs(argv) {
  const options = { dryRun: false, notes: false, out: "dist/release", version: null, base: "." };
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === "--dry-run") options.dryRun = true;
    else if (arg === "--notes") options.notes = true;
    else if (arg === "--out") options.out = argv[++i];
    else if (arg === "--version") options.version = argv[++i];
    else if (arg === "--base") options.base = argv[++i];
    else throw new Error(`unknown argument: ${arg}`);
  }
  if (!options.out) throw new Error("--out needs a directory");
  if (options.version === "") throw new Error("--version needs a value");
  return options;
}

function tagFromEnv() {
  const ref = process.env.GITHUB_REF ?? "";
  return ref.startsWith("refs/tags/") ? ref.slice("refs/tags/".length) : "";
}

if (import.meta.url === pathToFileURL(process.argv[1]).href) {
  try {
    const options = parseArgs(process.argv.slice(2));
    const version = options.version ?? readVersion(options.base);
    const found = checkRelease(options.base, version, tagFromEnv());
    for (const item of found) console.error(item);
    if (found.length > 0) process.exit(1);
    if (options.notes) {
      process.stdout.write(changelogSection(readFileSync(join(options.base, "CHANGELOG.md"), "utf8"), version));
      process.exit(0);
    }
    const files = buildRelease(options.base, options.out, version);
    for (const name of files) console.log(name);
    if (options.dryRun) console.log("dry-run: not publishing");
  } catch (error) {
    console.error(error instanceof Error ? error.message : String(error));
    process.exit(1);
  }
}
