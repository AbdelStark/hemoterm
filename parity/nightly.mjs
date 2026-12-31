#!/usr/bin/env node
import { spawnSync } from "node:child_process";
import { mkdirSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";

// Nightly volumes of RFC-0015. A run keeps its cases in memory, so each volume is split.
const VOLUMES = {
  native: { diff: 200_000, terminals: 200_000, patch: 50_000, session: 5_000, crash: 10_000 },
  wasm: { diff: 200_000, patch: 50_000, session: 5_000 },
};
const CHUNK = 10_000;

export function commands(target, run) {
  if (target === "mutants") return [["parity/mutants.mjs"]];
  const out = [];
  for (const [kind, cases] of Object.entries(VOLUMES[target])) {
    for (let i = 0; i < cases / CHUNK; i += 1) {
      out.push(["parity/run.mjs", "--kind", kind, "--cases", String(Math.min(CHUNK, cases)), "--seed", String(run * 1000 + i), "--target", target]);
    }
  }
  return out;
}

/** The text of the issue. It holds everything that a repeat needs. */
export function report(target, commit, args, output) {
  const tail = output.trim().split("\n").slice(-40).join("\n").slice(-4000);
  return `### ${target} on ${process.platform}-${process.arch}\n\nCommit ${commit}\n\n\`\`\`sh\nnode ${args.join(" ")}\n\`\`\`\n\n\`\`\`text\n${tail}\n\`\`\`\n`;
}

function main(argv) {
  const [target, run, dir, plant] = argv;
  if ((!VOLUMES[target] && target !== "mutants") || !/^\d+$/.test(run ?? "") || !dir) {
    console.error("usage: node parity/nightly.mjs native|wasm|mutants RUN_NUMBER REPORT_DIR [--plant-wrong-byte]");
    return 2;
  }
  for (const args of commands(target, Number(run))) {
    if (plant && args.includes("diff")) args.push(plant);
    console.log(`node ${args.join(" ")}`);
    const result = spawnSync("node", args, { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 });
    const output = `${result.stdout ?? ""}${result.stderr ?? ""}${result.error?.message ?? ""}`;
    process.stdout.write(output);
    if (result.status !== 0) {
      const commit = spawnSync("git", ["rev-parse", "HEAD"], { encoding: "utf8" }).stdout.trim();
      mkdirSync(dir, { recursive: true });
      writeFileSync(join(dir, `${target}-${process.platform}.md`), report(target, commit, args, output));
      return 1;
    }
  }
  return 0;
}

if (import.meta.url === pathToFileURL(process.argv[1]).href) process.exit(main(process.argv.slice(2)));
