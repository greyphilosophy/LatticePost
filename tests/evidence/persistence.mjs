/**
 * Can the response in an ML-DSA-65 signature carry its signed message?
 *
 * Research experiment only. Run "node persistence.mjs" in a terminal.
 * Tested on Node 24.24.0 with ML-DSA support. No dependencies or network.
 *
 * All keys and messages are generated here and discarded. There is no key or
 * message input, persistence or export. Never use this for real signatures.
 * The signing distribution is experimental, the code is variable-time and
 * the security of the construction has not been established.
 *
 * We replace ExpandMask with direct uniform sampling for an in-memory lab
 * control and two message-dependent distributions. The control uses the full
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

// An agreed profile fixes both the message length and the decoding rule.
// The profile and domain label are signed, with the empty FIPS context.
function frame(message, bits) {
  return Buffer.concat([
    Buffer.from('Test only / ML-DSA-65 recovery / v1\x00'), Buffer.of(bits), message
  ])
}

// A fixed shift delta in [-196,196] maps exactly one source value to every
// z in [low,low+width-1] if y is sampled over this interval expanded by 196
// at both ends. The source ranges overlap. The accepted ranges are disjoint.
function intervals(message, bits) {
  const low = new Int32Array(1280)
  if (bits === 0) {
    low.fill(-maxResponse)
    return {low, width: 2 * maxResponse + 1, source: 1048576}
  }
  assert([1, 2].includes(bits) && message.length === 160 * bits)
  const half = 1 << (bits - 1)
  const width = Math.floor(maxResponse / half)
  for (let i = 0; i < 1280; i++) {
    const pos = i * bits
    const symbol = (message[pos >> 3] >> (pos & 7)) & ((1 << bits) - 1)
    const k = symbol - half
    low[i] = k * width + (k >= 0 ? 1 : 0)
  }
  return {low, width, source: width + 2 * beta}
}

// Only the public key, signature and agreed bit count enter this function.
// Do not release a proposed message unless full signature verification passes.
function receive(publicKey, signature, bits) {
  if (signature.length !== 3309 || ![1, 2].includes(bits)) return null
  const output = Buffer.alloc(160 * bits)
  const half = 1 << (bits - 1)
  const width = Math.floor(maxResponse / half)
  for (let i = 0; i < 5; i++) {
    const z = unpack(signature, 48 + i * 640, 20, x => 524288 - x)
    for (let j = 0; j < 256; j++) {
      if (!z[j] || Math.abs(z[j]) > width * half) return null
      const symbol = Math.floor((z[j] - (z[j] > 0 ? 1 : 0)) / width) + half
      const pos = (256 * i + j) * bits
      output[pos >> 3] |= symbol << (pos & 7)
    }
  }
  return verify(null, frame(output, bits), publicKey, signature) ? output : null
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

function makeSample({s1, s2, t0, tr, A}, message, bits) {
  const mu = shake(Buffer.concat([tr, Buffer.of(0, 0), frame(message, bits)]), 64)
  const ranges = intervals(message, bits)
  trials: for (let trials = 1; trials <= 512; trials++) {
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
    return {sig, trials, y, c, w, encoded, count}
  }
  throw Error('No accepted response within the experimental iteration limit.')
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



// The test only ever uses synthetic messages and keys generated in this process.
// Keep per-coefficient quantities private. Return aggregate diagnostics only.
function measure({sig, trials, y, c, w, encoded, count}, key, message, bits, half) {
  const ranges = intervals(message,bits)
  const {low, width} = ranges
  const z = []
  let center = 0, edge = 0, hits=0
  const sd = Math.sqrt((width*width-1)/12)
  for (let i=0;i<5;i++) {
    const values = unpack(sig,48+i*640,20,x=>524288-x)
    const shift = product(key.s1[i], c)
    for(let j=0;j<256;j++){
      const d=signed(shift[j])
      const index = 256*i+j
      const pos=values[j]-low[index]
      assert(pos>=0 && pos<width)
      assert.equal(values[j]-d,y[i][j])
      assert(y[i][j]>=low[index]-beta && y[i][j]<low[index]-beta+ranges.source)
      const score = Math.sign(d)*(pos-(width-1)/2)/sd
      center += score
      half.center[index] += score
      if(pos<16 || pos>=width-16){
        hits++
        const side = Math.sign(d)*(pos<16?-1:1)
        edge+=side
        half.edge[index] += side
      }
    }
    z.push(ntt(values))
  }

  // Independently recompute the residual as Az - ct, using full t, not s1/s2.
  const hints=Buffer.alloc(61)
  let n=0
  for(let i=0;i<6;i++){
    const az=dot(key.A[i],z)
    const ct=product(key.fullT[i],c)
    const ct0=product(key.t0[i],c)
    for(let j=0;j<256;j++){
      const r=mod(az[j]-ct[j])
      const hi=high(r)
      const lo=signed(r-hi*2*gamma2)
      assert(Math.abs(lo)<gamma2-beta)
      assert(Math.abs(signed(ct0[j]))<gamma2)
      assert.equal(high(w[i][j]),hi)
      assert.equal((encoded[i*128+(j>>1)]>>((j&1)*4))&15,hi)
      if(high(mod(r+ct0[j]))!==hi)hints[n++]=j
    }
    hints[55+i]=n
  }
  assert.equal(n,count)
  assert(n<=55 && hints.equals(sig.subarray(3248)))
  const validated=bits===0?verify(null,frame(message,bits),key.publicKey,sig):message.equals(receive(key.publicKey,sig,bits))
  assert(validated)
  return {center:center/1280,edge:edge/1280,hits,trials}
}
function auditOne(){
  const key=makeKey()
  const pk=key.publicKey.export({type:'spki',format:'der'}).subarray(-1952)
  key.fullT=key.t0.map((row,i)=>{
    const hi=ntt(unpack(pk,32+i*320,10,x=>8192*x))
    return hi.map((v,k)=>mod(v+row[k]))
  })
  const seen=new Set()
  const outputs=[]

  const halfN=1024
  for(let bits=1;bits<=2;bits++){
    const m=Buffer.alloc(160*bits)
    const halves=Array.from({length:2},()=>({center:new Float64Array(1280),edge:new Float64Array(1280)}))
    const stats={bits,n:0,hits:0,trials:0,maxTrials:0}
    for(const half of halves){
      for(let i=0;i<halfN;i++){
        const sample=makeSample(key,m,bits)
        const {trials,hits}=measure(sample,key,m,bits,half)
        const fp=shake(sample.encoded,32).toString('hex')
        assert(!seen.has(fp),'Repeated commitment for one key')
        seen.add(fp)
        stats.n++
        stats.trials+=trials
        stats.hits+=hits
        stats.maxTrials=Math.max(stats.maxTrials,trials)
      }
    }
    for(const name of ['center','edge']){
      let sum=0
      for(let j=0;j<1280;j++)sum+=halves[0][name][j]*halves[1][name][j]
      stats[name]=sum/(1280*halfN*halfN)
    }
    outputs.push(stats)
  }
  console.log(JSON.stringify(outputs))
}
auditOne()
