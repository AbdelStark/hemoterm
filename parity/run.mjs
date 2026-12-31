#!/usr/bin/env node
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";

const root = new URL("..", import.meta.url).pathname;

function argValue(args, name, fallback) {
  const i = args.indexOf(name);
  if (i < 0 || i + 1 >= args.length) return fallback;
  return args[i + 1];
}

function run(cmd, args, opts = {}) {
  const result = spawnSync(cmd, args, {
    encoding: "utf8",
    cwd: root,
    maxBuffer: 32 * 1024 * 1024,
    ...opts,
  });
  if (result.error) {
    process.stderr.write(`${result.error.message}\n`);
    process.exit(1);
  }
  return result;
}

function bloodGen(stdin) {
  const result = run("blood", ["run", "hemoterm.parity.main"], { input: stdin });
  if (result.status !== 0) {
    process.stderr.write(result.stderr || result.stdout || "blood run failed\n");
    process.exit(result.status ?? 1);
  }
  return result.stdout;
}

function specCheck(kind, text) {
  return run("lake", ["exe", "hemoterm-spec", "check", "--kind", kind], {
    cwd: join(root, "spec"),
    input: text,
  });
}

function hexToBytes(hex) {
  const out = [];
  for (let i = 0; i + 1 < hex.length; i += 2) out.push(parseInt(hex.slice(i, i + 2), 16));
  return out;
}

function firstDiff(a, b) {
  const n = Math.min(a.length, b.length);
  for (let i = 0; i < n; i++) if (a[i] !== b[i]) return i;
  if (a.length !== b.length) return n;
  return -1;
}

function isWide(cp) {
  return (
    (cp >= 0x1100 && cp <= 0x115f) ||
    cp === 0x2329 ||
    cp === 0x232a ||
    (cp >= 0x2e80 && cp <= 0xa4cf && cp !== 0x303f) ||
    (cp >= 0xac00 && cp <= 0xd7a3) ||
    (cp >= 0xf900 && cp <= 0xfaff) ||
    (cp >= 0xfe10 && cp <= 0xfe19) ||
    (cp >= 0xfe30 && cp <= 0xfe6f) ||
    (cp >= 0xff00 && cp <= 0xff60) ||
    (cp >= 0xffe0 && cp <= 0xffe6) ||
    (cp >= 0x1f300 && cp <= 0x1faff) ||
    (cp >= 0x20000 && cp <= 0x3fffd)
  );
}

function clusterWidth(text) {
  for (const ch of text) {
    if (isWide(ch.codePointAt(0))) return 2;
  }
  return 1;
}

function decodeOps(bytes) {
  const chars = Buffer.from(bytes).toString("utf8");
  const ops = [];
  let i = 0;
  let offset = 0;
  const encoded = Buffer.from(chars, "utf8");
  while (i < chars.length) {
    const start = offset;
    if (chars[i] === "\u001b") {
      const rest = chars.slice(i);
      const m = rest.match(/^\u001b\[(\??)([0-9;]*)([A-Za-z])/);
      if (!m) {
        ops.push({ text: "invalid", start, end: encoded.length });
        break;
      }
      const raw = m[0];
      const priv = m[1];
      const params = m[2] === "" ? [] : m[2].split(";").map((n) => Number(n));
      const fin = m[3];
      let text = raw;
      if (priv === "?" && params[0] === 25 && fin === "h") text = "showCursor";
      else if (priv === "?" && params[0] === 25 && fin === "l") text = "hideCursor";
      else if (priv === "?" && params[0] === 2026 && fin === "h") text = "beginSync";
      else if (priv === "?" && params[0] === 2026 && fin === "l") text = "endSync";
      else if (fin === "H" && params.length === 0) text = "cup 0 0";
      else if (fin === "H" && params.length === 1) text = `cup ${params[0] - 1} 0`;
      else if (fin === "H" && params.length === 2) text = `cup ${params[0] - 1} ${params[1] - 1}`;
      else if (fin === "C") text = `cuf ${params[0] ?? 1}`;
      else if (fin === "K") text = "eraseLine";
      else if (fin === "J" && params[0] === 2) text = "clear";
      else if (fin === "m" && params.length === 0) text = "sgrReset";
      else if (fin === "m") text = `sgr ${params.join(" ")}`;
      else if (fin === "r" && params.length === 0) text = "resetScrollRegion";
      else if (fin === "r" && params.length === 2) text = `setScrollRegion ${params[0] - 1} ${params[1]}`;
      else if (fin === "S") text = `scrollUp ${params[0] ?? 1}`;
      const size = Buffer.byteLength(raw, "utf8");
      ops.push({ text, start, end: start + size });
      i += raw.length;
      offset += size;
    } else {
      let j = i + 1;
      while (j < chars.length && chars[j] !== "\u001b") j += 1;
      const text = chars.slice(i, j);
      const size = Buffer.byteLength(text, "utf8");
      ops.push({
        text: `write ${JSON.stringify(text)}`,
        start,
        end: start + size,
        write: true,
        width: clusterWidth(text),
      });
      i = j;
      offset += size;
    }
  }
  return ops;
}

function cellAt(ops, byte) {
  let row = 0;
  let col = 0;
  let known = false;
  for (const op of ops) {
    if (op.text.startsWith("cup ")) {
      const parts = op.text.split(" ");
      row = Number(parts[1]);
      col = Number(parts[2]);
      known = true;
    } else if (op.text.startsWith("cuf ")) {
      if (known) col += Number(op.text.split(" ")[1]);
    } else if (op.text.startsWith("setScrollRegion") || op.text.startsWith("scrollUp")) {
      known = false;
    }
    if (byte >= op.start && byte < op.end) {
      if (known) return { row, col, op: op.text };
      return { row: null, col: null, op: op.text };
    }
    if (op.write && known) col += op.width ?? 1;
  }
  return { row: null, col: null, op: "end" };
}

function leanBytes(line) {
  const dir = mkdtempSync(join(tmpdir(), "hemoterm-parity-"));
  const file = join(dir, "emit_case.lean");
  writeFileSync(file, `import Hemoterm.Golden
open Hemoterm
def emitCase (value : Json) : IO Unit :=
  match parseDiffCase value with
  | none => do
    IO.eprintln "invalid case"
    IO.Process.exit 2
  | some (tables, prev, next, cur, cur2, hint, caps, fresh, _) =>
    IO.println (toHex (charsUtf8 (Hemoterm.emit tables prev next cur cur2 hint caps fresh)))
def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  match jsonParse line with
  | some value => emitCase value
  | none => do
    IO.eprintln "invalid json"
    IO.Process.exit 2
`);
  const result = run("lake", ["env", "lean", "--run", file], {
    cwd: join(root, "spec"),
    input: line.endsWith("\n") ? line : `${line}\n`,
  });
  if (result.status !== 0) {
    process.stderr.write(result.stderr || "lean emit failed\n");
    process.exit(result.status ?? 1);
  }
  return result.stdout.trim();
}

function reportMismatch(seed, caseNo, line) {
  const parsed = JSON.parse(line);
  const got = hexToBytes(parsed.bytes ?? "");
  const wantHex = leanBytes(line);
  const want = hexToBytes(wantHex);
  const at = firstDiff(got, want);
  const ops = decodeOps(want);
  const cell = cellAt(ops, at < 0 ? 0 : at);
  const around = ops.filter((op) => at < 0 || (op.end > at - 8 && op.start < at + 8)).map((op) => op.text);
  console.error(`seed ${seed}`);
  console.error(`case ${caseNo}`);
  console.error(`first differing byte ${at}`);
  if (cell.row !== null) console.error(`cell ${cell.row} ${cell.col}`);
  else console.error(`operation ${cell.op}`);
  console.error(`decoded operations ${around.join(" | ")}`);
}

function plantWrongByte(text) {
  const lines = text.split("\n");
  for (let i = 0; i < lines.length; i++) {
    if (!lines[i]) continue;
    const parsed = JSON.parse(lines[i]);
    const bytes = hexToBytes(parsed.bytes ?? "");
    const write = decodeOps(bytes).find((op) => op.write);
    if (!write) continue;
    const at = write.start;
    bytes[at] = bytes[at] ^ 1;
    parsed.bytes = Buffer.from(bytes).toString("hex");
    lines[i] = JSON.stringify(parsed);
    return { text: lines.join("\n"), caseNo: i + 1 };
  }
  throw new Error("no glyph byte to plant");
}

function mismatchLine(output) {
  const m = output.match(/mismatch line (\d+):/);
  return m ? Number(m[1]) : 1;
}

export function parseArgs(argv) {
  const kind = argValue(argv, "--kind", "diff");
  const cases = Number(argValue(argv, "--cases", "2000"));
  const seed = argValue(argv, "--seed", process.env.GITHUB_RUN_NUMBER ?? "");
  const plant = argv.includes("--plant-wrong-byte");
  const target = argValue(argv, "--target", "native");
  return { kind, cases, seed, plant, target };
}

export function frameHash(text) {
  const hash = createHash("sha256");
  for (const line of text.split("\n")) {
    if (!line) continue;
    hash.update(Buffer.from(JSON.parse(line).bytes ?? "", "hex"));
  }
  return hash.digest("hex");
}

export async function loadWasm() {
  const file = join(root, "hemoterm.wasm");
  let bytes;
  try {
    bytes = readFileSync(file);
  } catch {
    console.error("hemoterm.wasm is missing; build it first");
    process.exit(1);
  }
  const module = await WebAssembly.compile(bytes);
  const instance = await WebAssembly.instantiate(module, {});
  instance.exports.__wasm_call_ctors?.();
  return { module, instance };
}

/** Runs one export that reads a case and writes bytes. */
export function wasmCase(instance, name, line, caseNo) {
  const e = instance.exports;
  const input = Buffer.from(line, "utf8");
  const inPtr = e.blood_alloc(input.length, 16) >>> 0;
  new Uint8Array(e.memory.buffer, inPtr, input.length).set(input);
  const outCap = 256 * 1024;
  const outPtr = e.blood_alloc(outCap, 16) >>> 0;
  let n;
  try {
    n = e[name](inPtr, input.length, outPtr, outCap) >>> 0;
  } catch (error) {
    console.error(`case ${caseNo}`);
    console.error(`trap ${error.message}`);
    throw error;
  }
  if (n === 0xffffffff) {
    console.error(`case ${caseNo}`);
    console.error("wasm refused the case");
    process.exit(1);
  }
  const bytes = Buffer.from(new Uint8Array(e.memory.buffer, outPtr, n));
  e.blood_free(inPtr, input.length);
  e.blood_free(outPtr, outCap);
  return bytes;
}

export async function replayWasm(text, loaded, kind = "diff") {
  const state = loaded ?? (await loadWasm());
  const lines = text.split("\n");
  const out = [];
  let caseNo = 0;
  for (const line of lines) {
    if (!line) continue;
    caseNo += 1;
    let bytes;
    try {
      bytes = wasmCase(state.instance, `ht_${kind}`, line, caseNo);
    } catch (error) {
      state.instance = null;
      throw error;
    }
    const parsed = JSON.parse(line);
    if (kind === "diff") parsed.bytes = bytes.toString("hex");
    else Object.assign(parsed, JSON.parse(bytes.toString("utf8")));
    out.push(JSON.stringify(parsed));
  }
  return `${out.join("\n")}\n`;
}

async function replayTarget(text, kind = "diff") {
  try {
    return await replayWasm(text, undefined, kind);
  } catch {
    process.exit(1);
  }
}

function checkDiff(seed, out, casesLabel) {
  const check = specCheck("diff", out);
  if (check.status !== 0) {
    process.stderr.write(check.stdout + check.stderr);
    const lineNo = mismatchLine(check.stdout + check.stderr);
    const line = out.split("\n").filter(Boolean)[lineNo - 1];
    reportMismatch(seed, lineNo, line);
    process.exit(check.status ?? 1);
  }
  console.log(casesLabel);
}

/** Patches and sessions. The generator writes the outputs of the native build, and the module computes them again. */
async function runState(kind, seed, request, target) {
  let out = bloodGen(`${request}\n`);
  if (target === "wasm") out = await replayTarget(out, kind);
  const check = specCheck(kind, out);
  if (check.status !== 0) {
    const text = check.stdout + check.stderr;
    const caseNo = mismatchLine(text);
    process.stderr.write(text);
    console.error(`seed ${seed}`);
    console.error(`case ${caseNo}`);
    console.error(out.split("\n")[caseNo - 1]);
    process.exit(check.status ?? 1);
  }
  console.log(`${out.split("\n").filter(Boolean).length} ${kind} cases matched`);
}

export async function main(argv = process.argv.slice(2)) {
  const { kind, cases, seed, plant, target } = parseArgs(argv);
  if (target !== "native" && target !== "wasm") {
    console.error("usage: node parity/run.mjs --kind golden|diff|patch|session|terminals|crash [--target native|wasm] [--cases N] [--seed N] [--plant-wrong-byte]");
    process.exit(2);
  }
  if (kind === "golden") {
    console.log("seed golden");
    let out = target === "wasm"
      ? await replayTarget(readFileSync(join(root, "parity/golden/diff.jsonl"), "utf8"))
      : bloodGen("golden\n");
    checkDiff("golden", out, "golden diff cases matched");
    for (const state of ["patch", "session"]) await runState(state, "golden", `golden ${state}`, target);
    return;
  }
  if (kind === "terminals") {
    const usedSeed = seed === "" ? String(Date.now()) : String(seed);
    console.log(`seed ${usedSeed}`);
    const result = run("blood", ["run", "hemoterm.parity.main"], {
      input: `terminals ${usedSeed} ${cases}\n`,
    });
    if (result.status !== 0) {
      process.stderr.write(result.stderr || result.stdout || "terminals comparison failed\n");
      process.exit(result.status ?? 1);
    }
    process.stdout.write(result.stdout);
    return;
  }
  if (kind === "crash") {
    const usedSeed = BigInt(seed === "" ? Date.now() : seed);
    console.log(`seed ${usedSeed}`);
    // Each run gets its own range. A failure prints the one seed that repeats it.
    const range = `${usedSeed * BigInt(cases)}:${cases}`;
    const result = run("blood", ["test", "hemoterm.parity", "-k", "crash and error faults", "--seeds", range]);
    process.stdout.write(result.stdout + result.stderr);
    if (result.status !== 0) process.exit(result.status ?? 1);
    if (!result.stdout.includes(`cases=${cases}`)) {
      console.error(`the test did not run ${cases} seeds`);
      process.exit(1);
    }
    return;
  }
  if (kind === "patch" || kind === "session") {
    const usedSeed = seed === "" ? String(Date.now()) : String(seed);
    console.log(`seed ${usedSeed}`);
    await runState(kind, usedSeed, `${kind} ${usedSeed} ${cases}`, target);
    return;
  }
  if (kind !== "diff") {
    console.error("usage: node parity/run.mjs --kind golden|diff|patch|session|terminals|crash [--target native|wasm] [--cases N] [--seed N] [--plant-wrong-byte]");
    process.exit(2);
  }
  const usedSeed = seed === "" ? String(Date.now()) : String(seed);
  console.log(`seed ${usedSeed}`);
  let native = bloodGen(`diff ${usedSeed} ${cases}\n`);
  if (target === "wasm") {
    let wasm = await replayTarget(native);
    if (!plant && frameHash(native) !== frameHash(wasm)) {
      console.error(`seed ${usedSeed}`);
      console.error("native and wasm32 frame hashes differ");
      process.exit(1);
    }
    if (plant) wasm = plantWrongByte(wasm).text;
    checkDiff(usedSeed, wasm, `${cases} diff cases matched`);
    return;
  }
  if (plant) native = plantWrongByte(native).text;
  checkDiff(usedSeed, native, `${cases} diff cases matched`);
}

if (import.meta.url === pathToFileURL(process.argv[1]).href) await main();
