#!/usr/bin/env node
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";

const root = new URL("..", import.meta.url);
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
const SIZES = [
  { rows: 24, cols: 80, key: "80x24" },
  { rows: 48, cols: 160, key: "160x48" },
];

export function readBudgets(path = new URL("bench/budgets.json", root)) {
  const budget = JSON.parse(readFileSync(path, "utf8"));
  if (budget?.schema !== "hemoterm.budgets/1") {
    throw new Error("bench/budgets.json: schema must be hemoterm.budgets/1");
  }
  if (!Number.isInteger(budget.unchanged_frame_bytes) || budget.unchanged_frame_bytes < 0) {
    throw new Error("bench/budgets.json: unchanged_frame_bytes must be a non-negative integer");
  }
  if (!budget.frames || typeof budget.frames !== "object") {
    throw new Error("bench/budgets.json: frames must be an object");
  }
  return budget;
}

export function metricName(workload) {
  if (workload === "stream-text" || workload === "stream-code" || workload === "stream-cjk") {
    return "bytes_per_delta";
  }
  return "bytes_per_frame";
}

export function checkReport(report, budgets) {
  const found = [];
  if (report?.schema !== "hemoterm.bench/1") {
    found.push("bytes: schema must be hemoterm.bench/1");
    return found;
  }
  if (!Array.isArray(report.results)) {
    found.push("bytes: results must be an array");
    return found;
  }
  const seen = new Set();
  for (const item of report.results) {
    const size = SIZES.find((entry) => entry.rows === item.rows && entry.cols === item.cols);
    if (!WORKLOADS.includes(item.workload) || !size) {
      found.push(`bytes: unexpected result ${item.workload} ${item.rows}x${item.cols}`);
      continue;
    }
    const metric = metricName(item.workload);
    const stats = item[metric];
    const key = `${item.workload} ${size.key}`;
    seen.add(key);
    if (!stats || !Number.isInteger(stats.median) || stats.median < 0) {
      found.push(`bytes: ${key} is missing an integer median`);
      continue;
    }
    const limit = budgets.frames?.[item.workload]?.[metric]?.[size.key]?.median;
    if (!Number.isInteger(limit) || limit < 0) {
      found.push(`bytes: ${key} has no median budget`);
      continue;
    }
    if (stats.median > limit) {
      found.push(`bytes: ${key} median ${stats.median} exceeds ${limit}`);
    }
  }
  for (const workload of WORKLOADS) {
    for (const size of SIZES) {
      const key = `${workload} ${size.key}`;
      if (!seen.has(key)) found.push(`bytes: missing ${key}`);
    }
  }
  return found;
}

export function runBench(outPath) {
  const env = {
    ...process.env,
    HEMOTERM_BENCH_BUILD: process.env.HEMOTERM_BENCH_BUILD ?? "release",
    HEMOTERM_BENCH_OS: process.env.HEMOTERM_BENCH_OS ?? (process.platform === "darwin" ? "macos" : process.platform),
  };
  const run = spawnSync("blood", ["run", "--release", "bench", "--", "--json", "--out", outPath], {
    cwd: new URL(".", root).pathname,
    encoding: "utf8",
    env,
    timeout: 50 * 60 * 1000,
  });
  if (run.error) throw run.error;
  if (run.status !== 0) {
    throw new Error(run.stderr || run.stdout || `blood run bench exited ${run.status}`);
  }
}

export function checkFile(file, budgets = readBudgets()) {
  return checkReport(JSON.parse(readFileSync(file, "utf8")), budgets);
}

function parseArgs(argv) {
  const args = { inFile: "", budgets: "" };
  for (let i = 0; i < argv.length; i += 1) {
    if (argv[i] === "--in" && argv[i + 1]) {
      args.inFile = argv[i + 1];
      i += 1;
    } else if (argv[i] === "--budgets" && argv[i + 1]) {
      args.budgets = argv[i + 1];
      i += 1;
    }
  }
  return args;
}

if (import.meta.url === pathToFileURL(process.argv[1]).href) {
  const args = parseArgs(process.argv.slice(2));
  let file = args.inFile;
  try {
    if (!file) {
      const dir = mkdtempSync(join(tmpdir(), "hemoterm-bytes-"));
      file = join(dir, "bench.json");
      runBench(file);
    }
    const budgets = args.budgets ? readBudgets(args.budgets) : readBudgets();
    const found = checkFile(file, budgets);
    for (const item of found) console.error(item);
    if (found.length > 0) process.exit(1);
    console.log("bytes: ok");
  } catch (error) {
    console.error(error.message);
    process.exit(1);
  }
}
