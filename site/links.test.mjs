import assert from 'node:assert/strict'
import { test } from 'node:test'
import { createLink, parseLink } from './js/links.mjs'

test('missing parameters default independently', () => {
  assert.deepEqual(parseLink(''), { scenario: 'fix-typo', seed: 0n })
  assert.deepEqual(parseLink('?seed=42'), { scenario: 'fix-typo', seed: 42n })
  assert.deepEqual(parseLink('?scenario=branches'), { scenario: 'branches', seed: 0n })
})

test('repeated and unknown parameters name the offending key', () => {
  assert.throws(() => parseLink('?scenario=branches&scenario=branches'), /repeated.*scenario/i)
  assert.throws(() => parseLink('?seed=1&seed=2'), /repeated.*seed/i)
  assert.throws(() => parseLink('?seed=1&%73eed=2'), /repeated.*seed/i)
  assert.throws(() => parseLink('?seed=1&input=hello'), /unknown.*input/i)
})

test('scenario must be a valid id in the scenario list', () => {
  for (const id of ['', 'Branches', 'fix_typo', 'a'.repeat(33)]) {
    assert.throws(() => parseLink(`?scenario=${id}`), /invalid scenario/i)
  }
  assert.throws(() => parseLink('?scenario=missing'), /unknown scenario/i)
})

test('seed must be decimal without leading zeros', () => {
  for (const seed of ['', '-1', '0x10', '01', '00', '+1', '1.5', '1e2', '1%0A']) {
    assert.throws(() => parseLink(`?seed=${seed}`), /seed.*decimal/i, seed)
  }
})

test('seed must fit in a u64', () => {
  assert.throws(() => parseLink('?seed=18446744073709551616'), /seed.*18446744073709551615/)
  assert.throws(() => parseLink(`?seed=${'9'.repeat(1000)}`), /seed/)
})

test('a share link contains only the current scenario and seed', () => {
  const scenarios = ['fix-typo', 'branches', 'wide-text', 'denied-edit', 'ext-reload', 'long-output']
  for (const scenario of scenarios) {
    for (const seed of [0n, 9007199254740993n, 18446744073709551615n]) {
      const link = createLink({ scenario, seed, input: 'private' })
      assert.equal(link, `?scenario=${scenario}&seed=${seed}`)
      assert.deepEqual(parseLink(link), { scenario, seed })
    }
  }
})

test('link creation refuses an unknown scenario or an invalid seed', () => {
  assert.throws(() => createLink({ scenario: 'missing', seed: 0n }), /scenario/)
  for (const seed of [-1n, 1n << 64n, 1]) {
    assert.throws(() => createLink({ scenario: 'branches', seed }), /seed/)
  }
})
