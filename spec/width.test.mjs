import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

const data = join(dirname(fileURLToPath(import.meta.url)), "data");

function parseRanges(name, columns) {
  const lines = readFileSync(join(data, name), "utf8").split("\n");
  const ranges = [];
  for (const line of lines) {
    if (!line || line.startsWith("#")) continue;
    const parts = line.split("\t");
    assert.equal(parts.length, columns, `${name}: ${line}`);
    const start = Number.parseInt(parts[0], 16);
    const stop = Number.parseInt(parts[1], 16);
    ranges.push({ start, stop, width: columns === 3 ? Number(parts[2]) : undefined });
  }
  return ranges;
}

function assertSorted(name, ranges) {
  assert.ok(ranges.length > 0, `${name} is empty`);
  for (let i = 0; i < ranges.length; i += 1) {
    const range = ranges[i];
    assert.ok(range.start <= range.stop, `${name} inverted ${range.start.toString(16)}`);
    if (i > 0) {
      assert.ok(ranges[i - 1].stop < range.start, `${name} overlap at ${range.start.toString(16)}`);
    }
  }
}

test("width table ranges are sorted, contiguous, and cover every scalar", () => {
  const ranges = parseRanges("width.tsv", 3);
  assertSorted("width.tsv", ranges);
  assert.equal(ranges[0].start, 0);
  assert.equal(ranges[ranges.length - 1].stop, 0x10ffff);
  for (let i = 1; i < ranges.length; i += 1) {
    assert.equal(ranges[i].start, ranges[i - 1].stop + 1);
  }
  for (const range of ranges) {
    assert.ok(range.width === 0 || range.width === 1 || range.width === 2);
  }
});

test("cluster property tables are sorted and do not overlap", () => {
  for (const name of ["pict.tsv", "prepend.tsv", "extend.tsv"]) {
    assertSorted(name, parseRanges(name, 2));
  }
  for (const name of ["gcb.tsv", "incb.tsv"]) {
    assertSorted(name, parseRanges(name, 3));
  }
});

test("UNICODE records version 18.0.0 and the source hashes", () => {
  const text = readFileSync(join(data, "UNICODE"), "utf8");
  assert.match(text, /^version 18\.0\.0\n/);
  assert.match(text, /a0cf29eacd00cfcaec4381c6b7c281685f18dbb4e7ff82b4076ccb342ca839aa {2}EastAsianWidth\.txt/);
  assert.match(text, /0736451de439ae7baf1425136617da495e09ee5afbe6e394374db7009ea08950 {2}UnicodeData\.txt/);
  assert.match(text, /80d00f8e616a0ef27fd6b8de3b758c06383b5d917e2977709578e68baf733bf1 {2}emoji-data\.txt/);
  assert.match(text, /0839dcb79e4ac639ecd538b1abf7c9d22e3f9dd265b7e182d33627aa4d75b45a {2}GraphemeBreakProperty\.txt/);
  assert.match(text, /09c928886a178fcafd93c29e4bd59073a058e5a100b716d425cb563ab50f68c9 {2}DerivedCoreProperties\.txt/);
  assert.match(text, /0468ce5e735a6e3f0e9d12ec006410e86cedc515c34706704c756808a6cf740e {2}HangulSyllableType\.txt/);
});
