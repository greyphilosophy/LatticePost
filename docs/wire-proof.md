# From a signature and profile tag to a checked payload

The verifier receives **3,309 signature bytes**, a trusted 1,952-byte public key and a profile tag agreed separately. If the tag travels alongside the signature, the packet uses 3,310 bytes. No additional copy of the payload is required. The profile determines the recovery rule and is itself included in the signed frame. Anyone can read the message.

[WirePacket.signedRound](../proofs/WirePacket.lean) proves that for every successful modeled signing attempt, the encoding is exactly 3,309 bytes and the correct tag recovers the original payload and signature fields. The theorem covers all 33 profiles, including 1,440 bytes. It makes no promise that the signer will find an acceptable attempt within a given budget.

**Recovering a candidate does not authenticate it.** [WirePacket.packetScore](../proofs/WirePacket.lean) gives the exact win condition for a submission with just a tag and bytes in the forgery game. The verifier still checks the recovered frame against the public key. Here the game requires a new pair of frame and reconstructed commitment relative to successful replies. Rejections spend a trial and leave that history unchanged.

[HonestVerification](../proofs/HonestVerification.lean) proves that successful modeled signing passes the public packet checks and the separate ordinary byte verifier. [StrongPackets](../proofs/StrongPackets.lean) checks byte freshness in the [strong comparison](strong-comparison.md), where every new valid tag and signature pair counts, even with a previously issued frame and commitment.

## How the packet is decoded

| Zero-based offset | Bytes | Content |
| --- | ---: | --- |
| 0 | 48 | Challenge seed |
| 48 | 3,200 | 1,280 little-endian 20-bit fields encoding $524288-z_i$ |
| 3,248 | 55 | Sorted hint positions within each row, then zero padding |
| 3,303 | 6 | Cumulative counts after each hint row |

[WireResponse](../proofs/WireResponse.lean) proves the response field round trip and the inverse of the signed intervals. For radix $k$, set $h=k/2$ and $w=\lfloor524091/h\rfloor$. Positive coefficients use digit $h+\lfloor(z-1)/w\rfloor$. Negative coefficients use $h-1-\lfloor(-z-1)/w\rfloor$. The reconstructed digit must put the coefficient back in its interval. This rejects zero and out-of-range coefficients. At fixed profile, the same response cannot encode two valid payloads.

[WireRadix](../proofs/WireRadix.lean) and [WireFrame](../proofs/WireFrame.lean) interpret the 1,280 digits least significant first. For each payload length $L$, Lean checks $256^L\le k^{1280}<256^{L+1}$. Decoding rejects integers at least $256^L$. Otherwise it emits exactly $L$ bytes, retaining high zero bytes. Tags 1 and 2 select radix 2 and 4. Even tags 6 through 64 select their own radix. Tag 255 selects radix 512. The remaining 223 tag values have no profile.

[WireHint](../proofs/WireHint.lean) relates the number of packed positions to the weight of the 1,536 Boolean hints. It recovers each row using the two adjacent cumulative counts, starting at zero. [WireSignature.parseSigIff](../proofs/WireSignature.lean) accepts a signature precisely when it satisfies the response and hint bounds and re-encodes to the original input. This rejects malformed lengths, duplicate positions, out-of-order positions, inconsistent counts and nonzero padding. The executable parser is a specification for public data.

## Which SHAKE input is being queried?

[WireInput](../proofs/WireInput.lean) and [WireDispatch](../proofs/WireDispatch.lean) use a pair consisting of the primitive and the complete input bytes. A requested output length only selects a prefix. This distinction matters for the two 34-byte inputs. The layouts follow the [C reference](../reference/latticepost.c), the [JavaScript prototype](../ML-DSA-65-intervals.mjs) and the relevant key generation and verification formats in [FIPS 204](https://doi.org/10.6028/NIST.FIPS.204). Direct independent mask sampling is specific to this experiment.

| Role | Primitive | Input in order | Input bytes |
| --- | --- | --- | ---: |
| Key generation root | SHAKE256 | Seed, `06 05` | 34 |
| Matrix polynomial | SHAKE128 | Public seed, column, row | 34 |
| Short polynomial | SHAKE256 | Short seed, index 0–10, `00` | 66 |
| Public key hash | SHAKE256 | Public seed, 1,536 packed 10-bit digits | 1,952 |
| Message digest | SHAKE256 | 64-byte public key hash, `00 00`, label including NUL, tag, payload | $103+L$ |
| Challenge | SHAKE256 | Digest, 1,536 packed 4-bit commitment digits | 832 |
| Challenge expansion | SHAKE256 | Challenge seed | 48 |

The label is `Test only / ML-DSA-65 recovery / v1` followed by a zero byte. Lean checks the 36-byte label length and rules out $103+L=832$ for every profile. Adding a 729-byte profile would require revisiting the layout. The parser re-encodes each candidate and compares the complete original input. A different suffix, an invalid column, a mismatched tag or an unrecognized string cannot be silently normalized onto a protected input. Each unrecognized pair has its own address. The proof establishes that distinct **inputs** have distinct addresses. Two outputs may still collide.

## What the quantum theorem covers

[WireOracle](../proofs/WireOracle.lean) proves that setup, both digest calls, the challenge seed and the expansion tape agree with the corresponding raw lookups. The proof of the quantum read preserves the entire state even for a superposition of arbitrary inputs, primitives and lengths. No address measurement is needed.

[WireGame](../proofs/WireGame.lean) supplies the rounded public key as bytes, interprets canonical payloads and records the verification points of successful attempts. Its strategy may operate on decoded signatures. The operations `attemptBytes` and `submitBytes` specialize this more general interface to byte replies and message-free submissions. Malformed submissions stop without a win. The game checks the ordinary verification equation and freshness after successful parsing.

[WireComparison.comparison](../proofs/WireComparison.lean) transfers the [shared stream bound](stream-interface.md) without additional loss. For one key, at most $2^{59}$ outside raw calls and $2^{104}$ signing attempts on every path, the result is

$$
P_{\rm wire}\le P_{\rm ordinary}+2D+C+2^{-133}.
$$

The ordinary reader makes zero signing requests. $D$ is the advantage of one paired Module-LWE decision test and $C$ is the success of the digest collision client. The last term covers the setup and signing comparisons. Fatal setup or signing errors end this experiment with no win. None of these results bounds the probability of ordinary retry exhaustion at a given message size.

## Reproduce the checks

Run `sh proofs/check.sh` for Lean alone or `sh proofs/check.sh --wire` from the repository root for the additional executable comparisons. The second command also needs Python 3.10 or newer, a C11 compiler and the [reference OpenSSL dependencies](../reference/README.md). It builds in temporary directories.

- [Lean vectors](../tests/WireVectors.lean) exercise the parser on valid and malformed inputs. [Python](../tests/wire_interface.py) compares all seven input layouts with independent encodings, including all matrix and short indices.
- The [C fixture](../tests/wire_reference.c) exercises all 256 tag values and compares framed data and synthetic signature bytes on all 33 profiles. It alternates the two interval endpoints and supplies nonempty hints. These synthetic packets exercise the codec only.
- [The existing public fixture](../tests/reference.c) supplies four actual signatures after OpenSSL verification. Lean recovers the expected framed messages at 160, 320, 413 and 640 bytes from the tag and signature only. These four examples do not measure signing time.

## What remains open

This is a proof about mathematical encoders, a decoder and an ideal-oracle game. The cross-language tests compare implementations on specific inputs. They do not prove that the C code or OpenSSL agrees with the specification for every input. The implementation of SHAKE, the distribution and lifetime of real mask randomness, timing, faults, memory safety and computational bounds on the remaining terms, including Module-SIS for strong unforgeability, still need independent justification. Every profile remains [experimental](production.md).
