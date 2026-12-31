import assert from "node:assert/strict";
import { test } from "node:test";
import { checkManifest, checkRepository, checkSource } from "./gates.mjs";

test("G-UNSAFE rejects std.Unsafe", () => {
  assert.equal(checkSource("tui", "tui/a.blood", "pub fn f() { provide { std.Unsafe } { } }").some((line) => line.includes("G-UNSAFE")), true);
});

test("G-AMBIENT rejects std.sys", () => {
  assert.equal(checkSource("tx", "tx/a.blood", "pub fn f() { std.sys.Stdio.eprintln(\"x\") }").some((line) => line.includes("G-AMBIENT")), true);
});

test("G-CAPS rejects a drifted manifest", () => {
  assert.equal(checkManifest("tui", "tui/package.blood", 'Package { name: "hemoterm.tui", caps: [.Fs] }').some((line) => line.includes("G-CAPS")), true);
});

test("G-VIS rejects an unmarked item", () => {
  assert.equal(checkSource("session", "session/a.blood", "fn hidden() {}").some((line) => line.includes("G-VIS")), true);
});

test("G-MAP rejects Map iteration", () => {
  assert.equal(checkSource("agent", "agent/a.blood", "pub fn f(m: Map<str, u64>) { for e in m.entries() { } }").some((line) => line.includes("G-MAP")), true);
});

test("INV-FIVE rejects a sixth service in a signature", () => {
  const five = "needs { LlmStream, ToolExec, hemoterm.session.SessionLog, Approval, Render }";
  const check = (src) => checkSource("agent", "agent/a.blood", src);
  assert.deepEqual(check(`pub fn App.step(mut a: App, e: Event) -> Wake\n    ${five} { f() }`), []);
  assert.deepEqual(check("pub layer ToolExec.Local: ToolExec needs { hemoterm.tx.Store } { }"), []);
  assert.deepEqual(check(`pub fn f() ${five.replace("Render", "Render, hemoterm.tx.Store")} { g() }`), ["agent/a.blood: INV-FIVE: a function needs hemoterm.tx.Store"]);
  assert.equal(check("priv fn f() fails { E } needs { ExtHost } { g() }").length, 1);
});

test("clean source passes", () => {
  assert.deepEqual(checkSource("tui", "tui/a.blood", "pub fn ready() -> bool { true }\n"), []);
});

test("a forbidden word in a comment does not trigger", () => {
  assert.deepEqual(checkSource("tui", "tui/a.blood", "// std.Unsafe std.sys. dbg(\npub fn ready() -> bool { true }\n"), []);
});

test("the repository currently passes", () => {
  assert.deepEqual(checkRepository("."), []);
});
