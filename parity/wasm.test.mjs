import assert from "node:assert/strict";
import { mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { checkFile, checkModule, gzip9Size, readBudget } from "./wasm.mjs";

const MODULE = "hemoterm.wasm";

function leb128(n) {
  const out = [];
  let value = n;
  do {
    let byte = value & 0x7f;
    value >>= 7;
    if (value !== 0) byte |= 0x80;
    out.push(byte);
  } while (value !== 0);
  return out;
}

function section(id, payload) {
  return [id, ...leb128(payload.length), ...payload];
}

function moduleWithOneImport() {
  const type = section(1, [1, 0x60, 0, 0]);
  const imports = section(2, [1, 1, 0x61, 1, 0x62, 0, 0]);
  return Buffer.from([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, ...type, ...imports]);
}

test("the module instantiates with an empty import object in Node.js", async () => {
  const found = await checkFile(MODULE);
  assert.deepEqual(found, []);
  const module = await WebAssembly.compile(readFileSync(MODULE));
  const instance = await WebAssembly.instantiate(module, {});
  assert.equal(WebAssembly.Module.imports(module).length, 0);
  assert.equal(typeof instance.exports.ht_frame, "function");
});

test("a fixture module with one import fails the gate", async () => {
  const bytes = moduleWithOneImport();
  const found = await checkModule(bytes, readBudget());
  assert.equal(found.some((line) => line.includes("import section is not empty")), true);
  const dir = mkdtempSync(join(tmpdir(), "hemoterm-wasm-"));
  const file = join(dir, "one-import.wasm");
  writeFileSync(file, bytes);
  const fileFound = await checkFile(file);
  assert.equal(fileFound.some((line) => line.includes("import section is not empty")), true);
  await assert.rejects(() => WebAssembly.instantiate(bytes, {}));
});

test("gzip -9 size is read from bench/budgets.json", () => {
  assert.equal(readBudget(), 716800);
  assert.equal(gzip9Size(Buffer.from("hemoterm")) > 0, true);
});

test("the module computes the draw vectors", async () => {
  const { instance } = await WebAssembly.instantiate(readFileSync(MODULE), {});
  const rows = readFileSync("parity/vectors/draw.tsv", "utf8").trim().split("\n").slice(1);
  assert.equal(rows.length, 5);
  for (const row of rows) {
    const [seed, id, lane, want] = row.split("\t").map(BigInt);
    assert.equal(BigInt.asUintN(64, instance.exports.ht_draw(seed, id, lane)), want);
  }
});
