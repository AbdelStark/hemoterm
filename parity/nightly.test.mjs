import assert from "node:assert/strict";
import { test } from "node:test";
import { body, publish } from "../tools/nightly-issue.mjs";
import { commands, report } from "./nightly.mjs";

test("the volumes are those of RFC-0015, and no seed repeats", () => {
  const state = { patch: 50_000, session: 5_000 };
  for (const [target, kinds] of [["native", { diff: 200_000, terminals: 200_000, crash: 10_000, ...state }], ["wasm", { diff: 200_000, ...state }]]) {
    for (const [kind, cases] of Object.entries(kinds)) {
      const runs = commands(target, 7).filter((args) => args.includes(kind));
      assert.equal(runs.reduce((sum, args) => sum + Number(args[args.indexOf("--cases") + 1]), 0), cases);
      assert.equal(new Set(runs.map((args) => args[args.indexOf("--seed") + 1])).size, runs.length);
    }
  }
  const seeds = (run) => commands("native", run).map((args) => args[args.indexOf("--seed") + 1]);
  assert.equal(seeds(7).some((seed) => seeds(8).includes(seed)), false);
});

test("a report has the seed, the commit and the command", () => {
  const text = report("wasm", "abc123", commands("wasm", 7)[0], "seed 7000\nmismatch line 1: diff bytes\n");
  assert.match(text, /Commit abc123/);
  assert.match(text, /^node parity\/run\.mjs --kind diff --cases 10000 --seed 7000 --target wasm$/m);
  assert.match(text, /mismatch line 1/);
});

test("the first failure opens an issue and the next one adds to it", () => {
  const issues = [{ number: 5, title: "Nightly parity failed", author: { login: "someone" } }];
  const calls = [];
  const gh = (args, input) => {
    calls.push([args[1], input]);
    if (args[1] === "list") return JSON.stringify(issues);
    if (args[1] === "create") issues.push({ number: 9, title: args[args.indexOf("--title") + 1], author: { login: "app/github-actions" } });
    return "";
  };
  assert.equal(publish(body(["first"], "url"), gh), null);
  assert.equal(publish(body(["second"], "url"), gh), 9);
  assert.deepEqual(calls.map(([name]) => name), ["list", "create", "list", "comment"]);
  assert.match(calls[3][1], /second/);
});

test("a job that leaves no report still gives a body with the run", () => {
  assert.match(body([], "https://example.test/run"), /without a report[\s\S]*https:\/\/example\.test\/run/);
});
