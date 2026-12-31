// RFC-0017 lists the scenarios that a share link can name.
const SCENARIOS = new Set(['fix-typo', 'branches', 'wide-text', 'denied-edit', 'ext-reload', 'long-output'])
const MAX_SEED = (1n << 64n) - 1n

function checkScenario(scenario) {
  if (!/^[a-z0-9-]{1,32}$/.test(scenario)) {
    throw new Error('Invalid scenario. Use 1 to 32 lowercase letters, digits or hyphens.')
  }
  if (!SCENARIOS.has(scenario)) throw new Error('Unknown scenario.')
}

function checkSeed(seed) {
  if (typeof seed !== 'bigint') throw new TypeError('seed must be a BigInt.')
  if (seed < 0n || seed > MAX_SEED) throw new RangeError(`seed must be between 0 and ${MAX_SEED}.`)
}

/** Read location.search before starting a run. A bad link throws an error naming the parameter. */
export function parseLink(search) {
  const params = new URLSearchParams(search)
  for (const name of params.keys()) {
    if (name !== 'scenario' && name !== 'seed') throw new Error(`Unknown parameter ${JSON.stringify(name)}.`)
    if (params.getAll(name).length > 1) throw new Error(`Repeated parameter ${name}.`)
  }

  const scenario = params.get('scenario') ?? 'fix-typo'
  checkScenario(scenario)
  const text = params.get('seed') ?? '0'
  // A u64 has at most 20 decimal digits. Bound the input before converting it to a BigInt.
  if (!/^(0|[1-9][0-9]{0,19})$/.test(text)) {
    throw new Error('seed must have 1 to 20 decimal digits and no leading zeros.')
  }
  const seed = BigInt(text)
  checkSeed(seed)
  return { scenario, seed }
}

/** Return a link relative to the current page. */
export function createLink({ scenario, seed }) {
  checkScenario(scenario)
  checkSeed(seed)
  return `?scenario=${scenario}&seed=${seed}`
}
