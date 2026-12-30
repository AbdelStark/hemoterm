#!/usr/bin/env node
import { mkdtempSync, writeFileSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, dirname } from "node:path";
import { fileURLToPath } from "node:url";
import { spawnSync } from "node:child_process";

const root = join(dirname(fileURLToPath(import.meta.url)), "refused");
const cases = [
  { file: "system_stdio.blood", name: "ambient_stdout" },
  { file: "unsafe.blood", name: "unsafe_code" },
];

let failed = 0;
for (const testCase of cases) {
  const dir = mkdtempSync(join(tmpdir(), "hemoterm-refused-"));
  try {
    writeFileSync(join(dir, "package.blood"), 'Package { name: "refuse", caps: [] }\n');
    writeFileSync(join(dir, "refuse.blood"), readFileSync(join(root, testCase.file)));
    const result = spawnSync("blood", ["--json", "check", "--all-errors"], {
      cwd: dir,
      encoding: "utf8",
    });
    const output = `${result.stdout}\n${result.stderr}`;
    let payload;
    try {
      payload = JSON.parse(result.stdout);
    } catch {
      console.error(`${testCase.file}: blood check did not return JSON\n${output}`);
      failed += 1;
      continue;
    }
    const diagnostics = payload.diagnostics ?? [];
    const matched = diagnostics.some(
      (line) => line.includes("service_wiring") && line.includes(testCase.name),
    );
    if (payload.ok !== false || !matched) {
      console.error(`${testCase.file}: expected service_wiring for ${testCase.name}\n${output}`);
      failed += 1;
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

if (failed > 0) {
  process.exit(1);
}
console.log(`refused ${cases.length} core capability cases with service_wiring`);
