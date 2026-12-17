/**
 * Can the response in an ML-DSA-65 signature carry its signed message?
 *
 * Research experiment only. Run "node ML-DSA-65-intervals.mjs" in a terminal.
 * Tested on Node 24.24.0 with ML-DSA support. No dependencies or network.
 *
 * All keys and messages are generated here and discarded. There is no key or
 * message input, persistence or export. Never use this for real signatures.
 * The signing distribution is experimental, the code is variable-time and
 * the security of the construction has not been established.
 *
 * We replace ExpandMask with direct uniform sampling for an in-memory lab
 * control and three message-dependent distributions. The control uses the full
 * mask range. The experimental profiles also restrict the accepted response.
 * The control is a comparison of rejection rates, not a FIPS signing module.
 * Node's independent ML-DSA-65 verifier checks all successful signatures.
 *
 * References
 *   https://doi.org/10.6028/NIST.FIPS.204  (Table 1 and Algorithms 6–8)
 *   https://eprint.iacr.org/2019/574       (related high-digit idea, §2.2.2)
 *   https://eprint.iacr.org/2022/1249      (theory of rejection sampling)
 *
 * Neither reference proves this construction secure. In particular the
 * challenge depends on the mask, and the signer performs other checks too.
 */
import assert from 'node:assert/strict'
import { createHash, generateKeyPairSync, randomBytes, verify } from 'node:crypto'

const q = 8380417
const roots = makeRoots()
const beta = 196                  // 49 nonzeros times 4
const maxResponse = 524091        // 2^19 - beta - 1
const gamma2 = 261888
const shake = (input, size, algorithm = 'shake256') =>
  createHash(algorithm, {outputLength: size}).update(input).digest()
const high = x => Math.floor((x + gamma2 - 1) / (2 * gamma2)) & 15
const mod = x => (x % q + q) % q
const signed = x => x > (q - 1) / 2 ? x - q : x

// The original profile bytes are 1 and 2. Tag 6 denotes a radix, not a bit count.
const formats = new Map([
  [1, {bytes: 160, radix: 2}],
  [2, {bytes: 320, radix: 4}],
  [6, {bytes: 413, radix: 6}]
])
const coefficients = 1280
const payloadLimit = 1n << (8n * 413n)
const attemptLimit = 512

function frame(message, profile) {
  return Buffer.concat([
    Buffer.from('Test only / ML-DSA-65 recovery / v1\x00'), Buffer.of(profile), message
  ])
}

// Integers and digits are least significant first. The two power-of-two
// profiles retain the original byte packing. The radix-six profile uses
// all 1280 digits, including leading zeroes, without arithmetic modulo 2^3304.
function encodeSymbols(message, profile) {
  const format = formats.get(profile)
  assert(format && message.length === format.bytes)
  const symbols = new Uint8Array(coefficients)
  if (profile === 6) {
    let value = BigInt('0x' + Buffer.from(message).reverse().toString('hex'))
    for (let i = 0; i < symbols.length; i++) {
      symbols[i] = Number(value % 6n)
      value /= 6n
    }
    assert.equal(value, 0n)
  } else {
    for (let i = 0; i < symbols.length; i++) {
      const pos = i * profile
      symbols[i] = (message[pos >> 3] >> (pos & 7)) & (format.radix - 1)
    }
  }
  return symbols
}

// The interval decoder has already checked the range of every symbol.
function decodeSymbols(symbols, profile) {
  const {bytes} = formats.get(profile)
  if (profile === 6) {
    let value = 0n
    for (let i = symbols.length - 1; i >= 0; i--)
      value = value * 6n + BigInt(symbols[i])
    if (value >= payloadLimit) return null
    return Buffer.from(value.toString(16).padStart(2 * bytes, '0'), 'hex').reverse()
  }
  const output = Buffer.alloc(bytes)
  for (let i = 0; i < symbols.length; i++) {
    const pos = i * profile
    output[pos >> 3] |= symbols[i] << (pos & 7)
  }
  return output
}

function intervals(message, profile) {
  const low = new Int32Array(coefficients)
  if (profile === 0) {
    low.fill(-maxResponse)
    return {low, width: 2 * maxResponse + 1, source: 1048576}
  }
  const symbols = encodeSymbols(message, profile)
  const half = formats.get(profile).radix / 2
  const width = Math.floor(maxResponse / half)
  for (let i = 0; i < low.length; i++) {
    const k = symbols[i] - half
    low[i] = k * width + (k >= 0 ? 1 : 0)
  }
  return {low, width, source: width + 2 * beta}
}

function symbolFor(z, half, width) {
  if (!z || Math.abs(z) > width * half) return -1
  return Math.floor((z - (z > 0 ? 1 : 0)) / width) + half
}

// Never release a recovered message before independent verification.
function receive(publicKey, signature, profile) {
  if (signature.length !== 3309 || !formats.has(profile)) return null
  const symbols = new Uint8Array(coefficients)
  const half = formats.get(profile).radix / 2
  const width = Math.floor(maxResponse / half)
  for (let i = 0; i < 5; i++) {
    const z = unpack(signature, 48 + i * 640, 20, x => 524288 - x)
    for (let j = 0; j < 256; j++) {
      const symbol = symbolFor(z[j], half, width)
      if (symbol < 0) return null
      symbols[256 * i + j] = symbol
    }
  }
  const output = decodeSymbols(symbols, profile)
  return output && verify(null, frame(output, profile), publicKey, signature) ? output : null
}

// Direct draws from a CSPRNG. The cutoff avoids modulo bias. Running out of
// bytes stops the experiment. A fresh draw is made for every signing iteration.
function sampleMask({low, source}) {
  const cut = 2 ** 32 - (2 ** 32 % source)
  const random = randomBytes(5300)
  let offset = 0
  return Array.from({length: 5}, (_, i) => {
    const v = new Float64Array(256)
    for (let j = 0; j < 256; j++) {
      let value
      do {
        value = random.readUInt32LE(offset)
        offset += 4
      } while (value >= cut)
      v[j] = low[256 * i + j] - beta + (value % source)
    }
    return v
  })
}

function makeSample({s1, s2, t0, tr, A}, message, profile) {
  const mu = shake(Buffer.concat([tr, Buffer.of(0, 0), frame(message, profile)]), 64)
  const ranges = intervals(message, profile)
  trials: for (let trials = 1; trials <= attemptLimit; trials++) {
    const y = sampleMask(ranges)
    const transformed = y.map(row => ntt(row.slice()))
    const w = A.map(row => dot(row, transformed))
    const encoded = Buffer.alloc(768)
    for (let i = 0; i < 6; i++) {
      for (let j = 0; j < 256; j++) {
        encoded[128 * i + (j >> 1)] |= high(w[i][j]) << ((j & 1) * 4)
      }
    }
    const seed = shake(Buffer.concat([mu, encoded]), 48)
    const c = challenge(seed)
    const sig = Buffer.alloc(3309)
    seed.copy(sig)

    // Compute z, enforce its allowed interval and pack 20 bits per coefficient.
    for (let i = 0; i < 5; i++) {
      const shift = product(s1[i], c)
      for (let j = 0; j < 256; j++) {
        const delta = signed(shift[j])
        assert(Math.abs(delta) <= beta)
        const idx = 256 * i + j
        const z = y[i][j] + delta
        const min = ranges.low[idx]
        if (z < min || z >= min + ranges.width) continue trials
        assert(Math.abs(z) <= maxResponse)
        const pos = 48 + Math.floor(idx * 20 / 8)
        const packed = (524288 - z) << ((idx & 1) * 4)
        sig[pos] |= packed & 255
        sig[pos + 1] = (packed >> 8) & 255
        sig[pos + 2] = (packed >> 16) & 255
      }
    }

    // Retain FIPS 204 Algorithm 7's remaining checks and hint representation.
    let count = 0
    for (let i = 0; i < 6; i++) {
      const cs2 = product(s2[i], c)
      const ct0 = product(t0[i], c)
      for (let j = 0; j < 256; j++) {
        const residual = mod(w[i][j] - cs2[j])
        const hi = high(residual)
        const lo = signed(residual - hi * 2 * gamma2)
        if (Math.abs(lo) >= gamma2 - beta || Math.abs(signed(ct0[j])) >= gamma2)
          continue trials
        assert.equal(hi, high(w[i][j]))
        if (high(mod(residual + ct0[j])) !== hi) {
          if (count === 55) continue trials
          sig[3248 + count++] = j
        }
      }
      sig[3303 + i] = count
    }
    return {sig, trials}
  }
  return {sig: null, trials: attemptLimit}
}

// Expand locally generated keys and check each coefficient against the
// corresponding Node public key. Only the tested seed-only DER format is used.
function makeKey() {
  const {publicKey, privateKey} = generateKeyPairSync('ml-dsa-65')
  const der = privateKey.export({type: 'pkcs8', format: 'der'})
  assert.equal(der.length, 54, 'Requires the Node 24.24.0 seed-only PKCS#8 layout')
  const material = shake(Buffer.concat([der.subarray(-32), Buffer.of(6, 5)]), 128)
  der.fill(0)
  const {pk, A} = expandPublicKey(publicKey)
  assert(material.subarray(0, 32).equals(pk.subarray(0, 32)))
  const s = []
  for (let i = 0; i < 11; i++) {
    const bytes = shake(Buffer.concat([material.subarray(32, 96), Buffer.of(i, 0)]), 500)
    const row = new Float64Array(256)
    for (let j = 0, k = 0; k < 256; j++) {
      const b = (bytes.readUInt8(j >> 1) >> ((j & 1) * 4)) & 15
      if (b < 9) row[k++] = 4 - b
    }
    s.push(row)
  }
  material.fill(0)
  const s1 = s.slice(0, 5).map(ntt)
  const t0 = A.map((row, i) => {
    const v = dot(row, s1)
    const t1 = unpack(pk, 32 + 320 * i, 10, x => x)
    for (let j = 0; j < 256; j++) {
      const x = mod(v[j] + s[5 + i][j])
      assert.equal(Math.floor((x + 4095) / 8192), t1[j])
      v[j] = x - t1[j] * 8192
    }
    return ntt(v)
  })
  return {publicKey, s1, t0, A, s2: s.slice(5).map(ntt), tr: shake(pk, 64)}
}

function dot(row, vector) {
  const out = new Float64Array(256)
  for (let i = 0; i < 256; i++) {
    let x = 0
    for (let j = 0; j < 5; j++) x += row[j][i] * vector[j][i]
    out[i] = x % q
  }
  inverseNTT(out)
  return out
}

function product(a, b) {
  const out = new Float64Array(256)
  for (let i = 0; i < 256; i++) out[i] = a[i] * b[i] % q
  inverseNTT(out)
  return out
}

// Only locally generated keys and signatures are used in this demonstration.
// SHAKE buffers have an explicit bound. Exhaustion stops the experiment.
function expandPublicKey(publicKey) {
  assert.equal(publicKey.asymmetricKeyType, 'ml-dsa-65')
  const pk = publicKey.export({format: 'der', type: 'spki'}).subarray(-1952)
  const A = []
  for (let row = 0; row < 6; row++) {
    A[row] = []
    for (let col = 0; col < 5; col++) {
      const input = Buffer.concat([pk.subarray(0, 32), Buffer.of(col, row)])
      const bytes = shake(input, 1024, 'shake128')
      const entry = new Float64Array(256)
      for (let i = 0, pos = 0; i < 256; pos += 3) {
        const value = bytes.readUIntLE(pos, 3) & 0x7fffff
        if (value < q) entry[i++] = value
      }
      A[row].push(entry)
    }
  }
  return { pk, A }
}

function challenge(seed) {
  const c = new Float64Array(256)
  const bytes = shake(seed, 256)
  let next = 8
  for (let i = 207; i < 256; i++) {
    let j
    do { j = bytes.readUInt8(next++) } while (j > i)
    c[i] = c[j]
    const bit = i - 207
    c[j] = 1 - 2 * ((bytes[bit >> 3] >> (bit & 7)) & 1)
  }
  return ntt(c)
}

// For 10- and 20-bit fields, three consecutive bytes always cover one value.
function unpack(bytes, offset, width, decode) {
  const values = new Float64Array(256)
  for (let i = 0; i < 256; i++) {
    const pos = offset + ((i * width) >> 3)
    const bits = bytes[pos] | (bytes[pos + 1] << 8) | (bytes[pos + 2] << 16)
    values[i] = decode((bits >>> ((i * width) & 7)) & ((1 << width) - 1))
  }
  return values
}

function makeRoots() {
  const table = new Float64Array(256)
  for (let i = 0, r = 1; i < 256; i++, r = r * 1753 % q) {
    const reversed = i.toString(2).padStart(8, '0').split('').reverse().join('')
    table[parseInt(reversed, 2)] = r
  }
  return table
}

// In-place transforms with exact integer products below 2^53.
function ntt(v) {
  let m = 0
  for (let len = 128; len; len >>= 1) {
    for (let a = 0; a < 256; a += len * 2) {
      const root = roots[++m]
      for (let j = a; j < a + len; j++) {
        const t = v[j + len] * root % q
        v[j + len] = (v[j] - t) % q
        v[j] = (v[j] + t) % q
      }
    }
  }
  return v
}

function inverseNTT(v) {
  let m = 256
  for (let len = 1; len <= 128; len <<= 1) {
    for (let a = 0; a < 256; a += len * 2) {
      const root = -roots[--m]
      for (let j = a; j < a + len; j++) {
        const t = v[j]
        v[j] = (t + v[j + len]) % q
        v[j + len] = (t - v[j + len]) * root % q
      }
    }
  }
  for (let j = 0; j < 256; j++) v[j] = ((v[j] * 8347681) % q + q) % q
}


function checkCodec() {
  for (const [profile, {bytes, radix}] of formats) {
    for (const value of [0, 1, 85, 170, 255]) {
      const payload = Buffer.alloc(bytes, value)
      assert.deepEqual(decodeSymbols(encodeSymbols(payload, profile), profile), payload)
    }
    assert.throws(() => encodeSymbols(Buffer.alloc(bytes + 1), profile))
    assert.throws(() => encodeSymbols(Buffer.alloc(bytes - 1), profile))
    const half = radix / 2
    const width = Math.floor(maxResponse / half)
    assert.equal(symbolFor(0, half, width), -1)
    for (const side of [-1, 1])
      assert.equal(symbolFor(side * (width * half + 1), half, width), -1)
    for (let j = 0; j < radix; j++) {
      const low = (j - half) * width + (j >= half ? 1 : 0)
      assert.equal(symbolFor(low, half, width), j)
      assert.equal(symbolFor(low + width - 1, half, width), j)
    }
  }
  const one = Buffer.alloc(413)
  one[0] = 6
  assert.deepEqual([...encodeSymbols(one, 6).slice(0, 3)], [0, 1, 0])
  const digits = new Uint8Array(coefficients)
  let value = payloadLimit
  for (let i = 0; i < digits.length; i++) {
    digits[i] = Number(value % 6n)
    value /= 6n
  }
  assert.equal(value, 0n)
  assert.equal(decodeSymbols(digits, 6), null)
  assert.equal(decodeSymbols(digits.fill(5), 6), null)
}

// Count capped requests, including failures. Never retry a failed request.
function run(profile, keys, requests, tested) {
  const bytes = formats.get(profile)?.bytes ?? 160
  const patterns = [0, 255, 0x55, 0xaa]
  const attempts = []
  let total = 0, verified = 0, negatives = 0
  for (let n = 0; n < requests; n++) {
    const key = keys[n % keys.length]
    const pattern = patterns[Math.floor(n / keys.length)]
    const input = pattern === undefined ? randomBytes(bytes) : Buffer.alloc(bytes, pattern)
    const {sig, trials} = makeSample(key, input, profile)
    total += trials
    attempts.push(trials)
    if (sig === null) {
      assert.equal(trials, attemptLimit)
      continue
    }
    assert.equal(sig.length, 3309)
    assert(verify(null, frame(input, profile), key.publicKey, sig))
    verified++
    if (!profile) continue
    assert.deepEqual(receive(key.publicKey, sig, profile), input)
    const altered = Buffer.from(sig)
    altered[48] ^= 1
    const changed = Buffer.from(sig)
    changed[50] ^= 8
    const wrong = Buffer.from(input)
    wrong[0] ^= 1
    assert.equal(verify(null, frame(wrong, profile), key.publicKey, sig), false)
    assert.equal(receive(key.publicKey, altered, profile), null)
    assert.equal(receive(key.publicKey, changed, profile), null)
    assert.equal(receive(keys[(n + 1) % keys.length].publicKey, sig, profile), null)
    negatives += 4
    for (const other of tested) {
      if (!other || other === profile) continue
      assert.equal(receive(key.publicKey, sig, other), null)
      negatives++
    }
  }
  assert(verified > 0)
  attempts.sort((a, b) => a - b)
  return {
    profile, recoveredBytes: profile ? bytes : 0, requests, verified,
    exhausted: requests - verified, negativeChecks: negatives,
    meanIterations: total / requests, p95: attempts[Math.ceil(requests * 0.95) - 1],
    maxIterations: attempts.at(-1)
  }
}

const mode = process.argv[2]
assert(process.argv.length <= 3 && [undefined, '--413', '--study', '--codec'].includes(mode),
  'Run without arguments or with --413, --study or --codec')
checkCodec()
if (mode === '--codec') {
  console.log('All three profile codecs passed.')
} else {
  const study = mode === '--study'
  const modes = study ? [2, 6] : mode === '--413' ? [0, 1, 2, 6] : [0, 1, 2]
  const keys = Array.from({length: study ? 20 : 5}, () => makeKey())
  console.log('ML-DSA-65 interval experiment.', keys.length, 'disposable keys. No security claim.')
  console.log('Mode 0 is the full-range control. Iterations include exhausted requests.')
  console.table(modes.map(profile => run(profile, keys, study ? 2000 : 200, study ? [1, 2, 6] : modes)))
}
