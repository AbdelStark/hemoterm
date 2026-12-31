import assert from "node:assert/strict";
import { mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { checkReport, metricName, readBudgets } from "./bytes.mjs";

const SIZES = [
  { rows: 24, cols: 80, key: "80x24" },
  { rows: 48, cols: 160, key: "160x48" },
];
const WORKLOADS = [
  "one-cell",
  "stream-text",
  "stream-code",
  "stream-cjk",
  "scroll",
  "style-churn",
  "full-repaint",
  "type",
];

function fixtureReport(median = 10) {
  const results = [];
  for (const workload of WORKLOADS) {
    for (const size of SIZES) {
      const metric = metricName(workload);
      results.push({
        workload,
        rows: size.rows,
        cols: size.cols,
        warmup: 200,
        frames: 2000,
        runs: 10,
        [metric]: { median, p95: median, total: median * 20000 },
      });
    }
  }
  return {
    schema: "hemoterm.bench/1",
    commit: "0".repeat(40),
    build: "release",
    target: "native-linux-x64",
    runner: { cpu: "unknown", os: "linux", ci: true },
    toolchain: { blood: "0.0.28", node: "24.x" },
    results,
  };
}

function fixtureBudgets(median = 10) {
  const frames = {};
  for (const workload of WORKLOADS) {
    const metric = metricName(workload);
    frames[workload] = { [metric]: {} };
    for (const size of SIZES) {
      frames[workload][metric][size.key] = { median };
    }
  }
  return {
    schema: "hemoterm.budgets/1",
    "hemoterm.wasm": { gzip9_bytes: 716800 },
    unchanged_frame_bytes: 0,
    frames,
  };
}

test("a report at the budget passes", () => {
  assert.deepEqual(checkReport(fixtureReport(10), fixtureBudgets(10)), []);
});

test("a budget lowered by one byte fails the job", () => {
  const found = checkReport(fixtureReport(10), fixtureBudgets(9));
  assert.equal(found.some((line) => line.includes("exceeds 9")), true);
});

test("a missing workload fails the job", () => {
  const report = fixtureReport(10);
  report.results = report.results.filter((item) => item.workload !== "scroll");
  const found = checkReport(report, fixtureBudgets(10));
  assert.equal(found.some((line) => line.includes("missing scroll")), true);
});

test("checked-in budgets keep the wasm gzip limit", () => {
  const budgets = readBudgets();
  assert.equal(budgets["hemoterm.wasm"].gzip9_bytes, 716800);
  assert.equal(budgets.unchanged_frame_bytes, 0);
});

test("a lowered checked-in budget fails a report that matches the current limit", () => {
  const budgets = readBudgets();
  const stream = budgets.frames["stream-text"].bytes_per_delta["80x24"].median;
  const report = fixtureReport(0);
  for (const item of report.results) {
    const metric = metricName(item.workload);
    const size = item.cols === 80 ? "80x24" : "160x48";
    item[metric].median = budgets.frames[item.workload][metric][size].median;
  }
  const dir = mkdtempSync(join(tmpdir(), "hemoterm-bytes-"));
  const path = join(dir, "budgets.json");
  const lowered = JSON.parse(readFileSync(new URL("./budgets.json", import.meta.url), "utf8"));
  lowered.frames["stream-text"].bytes_per_delta["80x24"].median = stream - 1;
  writeFileSync(path, JSON.stringify(lowered));
  const found = checkReport(report, JSON.parse(readFileSync(path, "utf8")));
  assert.equal(found.some((line) => line.includes("stream-text 80x24")), true);
});
