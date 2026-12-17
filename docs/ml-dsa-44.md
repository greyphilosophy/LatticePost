# Can public message recovery exceed a work factor of 2¹²⁸?

**Open for the ML-DSA-44 interval signer.** A public recovery filter can preserve an ordinary forgery bound when it obtains every candidate from the ordinary signer. The C experiment instead chooses its own masks. It demonstrates recovery and verification, with no established security level.

## What would count as success?

Use one fresh key across all 33 profiles. The goal is to keep the probability of producing any new valid packet **strictly below one half** for every strategy with at most $2^{128}$ units of work. The budget includes equality. The verifier checks one final classical submission. Exact replays lose. A second valid signature on the same frame counts. A generic rejection consumes a trial and adds no packet to the issued history. A fatal error ends the experiment without a win.

Define the machine and prices before evaluating this claim. A classical instruction, a quantum gate and a coherent query to a whole ideal hash function have different costs. Classical and quantum work bounds each require their own justification. In a quantum experiment here, the signing interface and packet are still classical. Charge the whole run, including memory, oracle access, signing attempts and output conversion.

[FIPS 204, Tables 1 and 2](https://doi.org/10.6028/NIST.FIPS.204) assigns the ordinary parameter set Category 2. [NIST's benchmark](https://csrc.nist.gov/projects/post-quantum-cryptography/post-quantum-cryptography-standardization/evaluation-criteria/security-%28evaluation-criteria%29) compares resources with finding a collision in a 256-bit hash.

**Why the unit matters.** In its original evaluation criteria, NIST illustrates that benchmark with an estimate of $2^{146}$ classical logic gates for SHA3-256 collision search. A single hash evaluation takes many gates. This makes a goal above $2^{128}$ classical gates plausible in scale. It supplies no estimate for forging LatticePost, no quantum gate bound and no conversion into the project's weighted work units. A collision by itself is insufficient to establish a valid new packet.

Even a hypothetical bound of exactly one half at the budget would leave the strict goal open. To support the claim, an external security result would need to cover the same success threshold, signing access, computational model and total resources after conversion.

## When does ordinary security carry over?

[Recall44.lean](../proofs/Recall44.lean) proves an exact statement about the winning event. Give the ordinary verifier the frame reconstructed from the tag and the response, together with the unchanged signature. The conversion abstains when decoding fails. Ordinary verification checks the whole signature, including the hint encoding. It uses no secret, signing call or additional hash query.

| Signing interface | What follows |
| --- | --- |
| No signing calls | With the same public key, the converted submission wins ordinary verification exactly when the recovery packet wins. This applies to the C design in the public-key-only game. |
| Reference thought experiment using an ordinary signer | Request an ordinary signature on the framed message on every attempt. Return it if and only if the public decoder recovers the requested bytes. The strong win events agree even after adaptive retries. |
| Implemented interval signer | The verification implication still holds. The ordinary signing service does not supply the modified distribution or its rejection history. The preceding transfer alone cannot cover adaptive signing here. |

### Why discarded signatures matter

The ordinary challenger records every frame and signature it returned, even if the recovery layer discarded it. Suppose a valid final packet maps to such a recorded pair. The signed frame fixes the tag and payload. The signature bytes are identical and the decoder is deterministic. The earlier signature therefore decoded to the requested payload and would have been released. That makes the packet an exact replay. Conversely, each replay maps to a recorded pair. Lean checks both directions for every history, including repeated messages and different tags.

This gives a **conditional** route to the target. For the ordinary-signer experiment, run the public filter on each ordinary reply and expose only the prescribed result to the strategy. This preserves its view, provided all signing responses are classical, the ordinary service matches the chosen signer and the wrapper reveals no additional private behavior. The argument does not rewind the strategy. If the ordinary strong-forgery bound is below one half at the resulting budget, the recovery bound is below one half as well. Include up to one ordinary signing call and a public decode per attempt, plus final conversion. A bound that covers only successful releases would be insufficient. Lean checks the event identity. The simulation, costs and ordinary hardness are separate obligations.

The reference mode assumes fresh randomized ordinary signatures. Repeating a deterministic signature on a fixed frame could only repeat a failed decoding. Even with fresh randomness, this mode offers no useful completion guarantee. For scale, in a **toy model** with 1,024 independent fair response signs, matching a prescribed 128-byte sign pattern has probability $2^{-1024}$ per draw. This illustration makes no distribution claim about actual signatures. It explains why the C signer instead samples near message-selected intervals.

### What remains for the implemented signer?

A sufficient route is a simulation of its full adaptive view using allowed ordinary resources. If replacing real trials by that simulation changes the win probability by at most $e$ and the simulated win implies an ordinary strong forgery with additional failure probability at most $d$, the required inequality is

$$
P_{\rm ordinary}(\text{converted resources})+e+d < 1/2.
$$

The simulation must account for retries, exhausted calls, the hash of the actual commitment, and consistency with previous successful replies. A simulator that changes a verification oracle must charge for the effect on the final verdict too. All three quantities remain unbounded at the level needed here. The [existing strong comparison](strong-comparison.md) is parameter-specific and cannot supply them here.

## What was built and checked

The [C reference](../reference/README.md) uses the ML-DSA-44 public key and signature layouts with an experimental interval signer. The recipient supplies a trusted 1,312-byte public key and an agreed tag. The signature occupies 2,420 bytes, or 2,421 bytes with an explicit tag. Recovery is public. The implementation releases the payload only after ordinary OpenSSL verification of the reconstructed frame.

| Byte offset | Bytes | Field |
| ---: | ---: | --- |
| 0 | 32 | Challenge seed |
| 32 | 2,304 | 1,024 little-endian 18-bit fields encoding $131072-z_i$ |
| 2,336 | 80 | Hint positions and canonical padding |
| 2,416 | 4 | Cumulative hint counts |

The frame uses the ASCII label `Test only / ML-DSA-44 recovery / v1.0`, a NUL, the tag and the fixed-size payload. The context is empty. The label length keeps every frame digest input distinct in length from the 832-byte commitment hash input, including at the 729-byte profile. Tags 1 and 2 use radices 2 and 4. Even tags 6 through 64 use their own radix. Tag 255 uses radix 512.

For radix $k$, the payload holds $\lfloor\log_{256}(k^{1024})\rfloor$ whole bytes. Use 1,024 digits, least significant first. For digit $j$ set $u=j-k/2$ and $w=\lfloor130993/(k/2)\rfloor$. Its interval starts at $uw+\mathbf 1_{u\ge 0}$ and spans $w$ integers. Extend both ends by 78 to draw the mask, then reject any response outside the intended interval. The other signing checks still apply.

[Codec44.lean](../proofs/Codec44.lean) checks capacities, field packing and payload recovery for a response inside all prescribed intervals. It does not prove honest ML-DSA verification or unforgeability. The checks below exercise the C and modeled encodings separately.

## Measured retries

One random payload per profile on each of 32 disposable keys. The last two columns count verified, byte-exact recoveries in the same run at two cutoffs. The 425-byte trial used all 425 bytes. The separate 413-byte demo pads with 12 agreed zero bytes and checks the entire recovered buffer.

| Payload bytes | Median attempts | Mean attempts | Maximum | By 512 | By 131,072 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 128 | 8.5 | 9.41 | 33 | 32/32 | 32/32 |
| 256 | 21.5 | 26.84 | 97 | 32/32 | 32/32 |
| 330 | 109 | 120.31 | 273 | 32/32 | 32/32 |
| 384 | 217.5 | 268.59 | 1,023 | 28/32 | 32/32 |
| 425 | 734 | 962.97 | 2,984 | 11/32 | 32/32 |

These measurements are signing costs. They provide no estimate of forgery work. The larger profiles serve as codec and exhaustion tests. Use disposable keys only.

### Reproduce

From the project root, with the [reference prerequisites](../reference/README.md#run), run the following commands. The study generates fresh data. The [recorded counts](../tests/retries44.csv) came from GCC 14.2 and OpenSSL 3.5.10.

```sh
sh reference/check.sh
sh proofs/check.sh --wire
cc -O2 -std=c11 -DLP_ML_DSA=44 tests/retries.c -lcrypto -o /tmp/lp44-study
/tmp/lp44-study > /tmp/lp44.csv && python3 tests/retries.py --44 /tmp/lp44.csv
```
