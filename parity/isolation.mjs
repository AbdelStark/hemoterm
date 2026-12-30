#!/usr/bin/env node
import { readFileSync } from "node:fs";
import { spawnSync } from "node:child_process";
import { pathToFileURL } from "node:url";

export const oraclePaths = ["spec/**", "parity/golden/**", "parity/vectors/**", "docs/rfcs/**"];
export const implementationPaths = [
  "tui/**",
  "tx/**",
  "session/**",
  "agent/**",
  "ext/**",
  "web/**",
  "host/**",
];

function matches(path, pattern) {
  const prefix = pattern.replace(/\/\*\*$/, "/");
  return path === prefix.slice(0, -1) || path.startsWith(prefix);
}

export function classify(path) {
  if (oraclePaths.some((pattern) => matches(path, pattern))) return "oracle";
  if (implementationPaths.some((pattern) => matches(path, pattern))) return "implementation";
  return null;
}

export function checkIsolation(files, labels = [], body = "") {
  const oracle = files.filter((path) => classify(path) === "oracle");
  const implementation = files.filter((path) => classify(path) === "implementation");
  if (oracle.length === 0 || implementation.length === 0) return [];
  if (!labels.includes("spec-change")) {
    return ["pull request touches both specification and implementation paths"];
  }
  if (!/RFC-\d+/.test(body)) {
    return ["spec-change pull request must name the RFC sentence it changes"];
  }
  return [];
}

function eventPayload() {
  const path = process.env.GITHUB_EVENT_PATH;
  if (!path) return null;
  return JSON.parse(readFileSync(path, "utf8"));
}

function changedFiles(base) {
  const run = spawnSync("git", ["diff", "--name-only", `${base}...HEAD`], { encoding: "utf8" });
  if (run.status !== 0) {
    throw new Error(run.stderr || `git diff against ${base} failed`);
  }
  return run.stdout.split("\n").filter(Boolean);
}

export function checkPullRequest(base, labels, body) {
  return checkIsolation(changedFiles(base), labels, body);
}

if (import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (process.env.GITHUB_EVENT_NAME && process.env.GITHUB_EVENT_NAME !== "pull_request") {
    console.log(`isolation: skipped on ${process.env.GITHUB_EVENT_NAME}`);
    process.exit(0);
  }
  const event = eventPayload();
  const pull = event?.pull_request;
  const base = process.env.ISOLATION_BASE || pull?.base?.sha || "origin/main";
  const labels = (pull?.labels ?? []).map((label) => label.name);
  const body = pull?.body ?? "";
  let found;
  try {
    found = checkPullRequest(base, labels, body);
  } catch (error) {
    console.error(error.message);
    process.exit(1);
  }
  for (const item of found) console.error(item);
  if (found.length > 0) process.exit(1);
  console.log("isolation: ok");
}
