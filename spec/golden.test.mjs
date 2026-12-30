import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, readdirSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

const spec = dirname(fileURLToPath(import.meta.url));
const golden = join(spec, "..", "parity", "golden");
const kinds = ["diff", "patch", "session", "width"];

function run(args, input) {
  return spawnSync("lake", ["exe", "hemoterm-spec", ...args], {
    cwd: spec,
    input,
    encoding: "utf8",
  });
}

function goldenText(kind) {
  return readFileSync(join(golden, `${kind}.jsonl`), "utf8");
}

function flipHexField(line, field) {
  const key = `"${field}":"`;
  const at = line.indexOf(key);
  assert.notEqual(at, -1, `missing ${field}`);
  const start = at + key.length;
  assert.notEqual(line[start], '"', `${field} is empty`);
  const flipped = line[start] === "0" ? "1" : "0";
  return line.slice(0, start) + flipped + line.slice(start + 1);
}

test("golden twice gives equal files", () => {
  const first = mkdtempSync(join(tmpdir(), "hemoterm-golden-"));
  const second = mkdtempSync(join(tmpdir(), "hemoterm-golden-"));
  assert.equal(run(["golden", "--out", first]).status, 0);
  assert.equal(run(["golden", "--out", second]).status, 0);
  assert.deepEqual(readdirSync(first).sort(), kinds.map((kind) => `${kind}.jsonl`));
  for (const kind of kinds) {
    assert.equal(
      readFileSync(join(first, `${kind}.jsonl`), "utf8"),
      readFileSync(join(second, `${kind}.jsonl`), "utf8"),
    );
    assert.equal(readFileSync(join(first, `${kind}.jsonl`), "utf8"), goldenText(kind));
  }
});

test("check accepts the committed golden files", () => {
  for (const kind of kinds) {
    const result = run(["check", "--kind", kind], goldenText(kind));
    assert.equal(result.status, 0, result.stderr);
  }
});

test("check reports one flipped byte in each kind", () => {
  const cases = [
    ["diff", (text) => {
      const lines = text.trimEnd().split("\n");
      const index = lines.findIndex((line) => !line.includes('"bytes":""'));
      lines[index] = flipHexField(lines[index], "bytes");
      return lines.join("\n") + "\n";
    }],
    ["patch", (text) => {
      const lines = text.trimEnd().split("\n");
      const index = lines.findIndex((line) => line.includes('"result":"'));
      lines[index] = flipHexField(lines[index], "result");
      return lines.join("\n") + "\n";
    }],
    ["session", (text) => {
      const lines = text.trimEnd().split("\n");
      lines[0] = flipHexField(lines[0], "bytes");
      return lines.join("\n") + "\n";
    }],
    ["width", (text) => text.replace('"width":1', '"width":2')],
  ];
  for (const [kind, flip] of cases) {
    const result = run(["check", "--kind", kind], flip(goldenText(kind)));
    assert.equal(result.status, 1, `${kind}: ${result.stdout}${result.stderr}`);
    assert.match(result.stdout, /^mismatch line /);
  }
});

test("invalid input gives exit code 2", () => {
  for (const kind of kinds) {
    const result = run(["check", "--kind", kind], "{\n");
    assert.equal(result.status, 2);
  }
  assert.equal(run(["check", "--kind", "nope"]).status, 2);
  assert.equal(run(["golden"]).status, 2);
  assert.equal(run([]).status, 2);
});
