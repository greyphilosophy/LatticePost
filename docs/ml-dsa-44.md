# Can public message recovery exceed a work factor of 2¹²⁸?

**Open for the ML-DSA-44 interval signer.** A public recovery filter can preserve an ordinary forgery bound when it obtains every candidate from the ordinary signer. The C experiment chooses its own masks. Lean checks the modeled signing distribution, honest verification and a [conditional strong comparison](comparison-44.md). The latter has additional terms without numerical security bounds.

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

## What the interval signer proof establishes

The signing question has two answers. **For fixed hashes we can count the distribution exactly.** For an ideal random challenge table we can also replace the signer by a direct simulation and bound how much any modeled test can notice. Both results use the full relation $t=A s_1+s_2$ modulo $q$. The ordinary public key contains only its rounded part $t_1$ along with the matrix seed.

### What happens on one attempt?

Fix a profile and let $w$ be the width of each response interval. The signer samples an offset in $[0,w+156)$ for each of the 1,024 coefficients, then subtracts 78 and adds the corresponding lower endpoint. Its seed is $v=H(\mu,\operatorname{HighBits}(Ay))$. The expanded challenge $c$ gives the response $z=y+c s_1$.

For a **fixed** seed, every coefficient of $c s_1$ and $c s_2$ has magnitude at most $39\cdot2=78$. For the proof, rotate each offset by the corresponding displacement minus 78 modulo $w+156$. This is a permutation. The signer itself never wraps a response. In the new coordinates the interval check accepts exactly the first $w$ slots. Those slots directly specify the response. The rest give the same generic rejection as before.

The remaining checks still matter. From $A,t,c,z$ the simulator computes

$$
Az-ct = Ay-cs_2 \pmod q.
$$

The strict low-part guard keeps the commitment's high digits unchanged when $c s_2$ is added back. The simulator can reconstruct the low part $t_0$ from full $t$. It checks the response bound, the centered $ct_0$ bound and the weight of the hint. [Sign44](../proofs/Sign44.lean) and [Attempt44](../proofs/Attempt44.lean) prove the equalities, including agreement on the hash input for a release and recovery of the payload from its packed response.

### Exact counts with the actual hash lookup

A real seed depends on the mask. Simply pretending the seed was independent would skip a proof obligation. [Fixed44](../proofs/Fixed44.lean) sums over candidate seeds, keeps a release only when the fixed hash at its reconstructed input returns that seed, and uses the permutation separately for each seed. For each original mask exactly one seed matches. **The denominator counts masks alone.** Dividing by the number of seeds again would give a different law.

[Bounded44](../proofs/Bounded44.lean) extends this argument to finite mask and challenge draws. The theorem `boundedTranscript` gives the same count for any adaptive binary test using fresh uniform mask words on each attempt. The counting formula uses $A$, full $t$, the two fixed tables and the test. It has no $s_1$ or $s_2$ input. The test can choose new profiles, lower endpoints and digests after seeing a signature, a retry or a fatal error. It can stop on the first fatal error or at a retry limit. With an attempt cap of $T$, both sides count all unused tapes through attempt $T$.

The exact formula can require enumerating the seed space. Its value is that it explains which key information the distribution depends on even for fixed tables. It gives no efficient public-key sampling algorithm.

| Finite input | What Lean checks |
| --- | --- |
| [Mask buffer](../proofs/Mask44.lean) | Among 1,069 independent uniform 32-bit words, keep the first 1,024 residues passing the cutoff. On success the offsets have exactly the uniform law. Failure has probability at most $2^{-416}$ per attempt at every width. |
| [Challenge buffer](../proofs/Challenge44.lean) | Eight sign bytes and 248 index bytes must produce 39 terms. For any fixed signs, at most a $2^{-433}$ fraction of uniform index strings fail. With uniform index strings conditional on signs at each seed, summing over all $2^{256}$ seeds bounds the chance of any bad seed by $2^{-177}$. This last inference uses a union bound and needs no independence across seeds. |

The count identity itself requires no randomness assumption on either hash table. The numerical challenge failure estimate requires the stated uniformity. A fixed SHAKE implementation does not acquire that guarantee from this counting argument.

### Simulating adaptive calls in the ideal model

For the quantitative comparison, take a uniform expanded $4\times4$ matrix in the transform domain, an independent uniform challenge table, a total expansion function, and fresh uniform offsets. Signing requests and replies are classical. The simulator draws a fresh seed, applies the interval gate and the remaining checks, and writes the seed at the reconstructed commitment only on release. A rejected attempt leaves the table untouched.

[Adaptive44](../proofs/Adaptive44.lean) proves exact equality with that fresh-seed experiment. [Peak44](../proofs/Peak44.lean) then bounds the average over matrices of the largest probability of any commitment point by $2^{-2280}$. The maximum includes all 33 widths, arbitrary lower endpoints, digests and targets chosen after seeing the matrix. This is an average over expanded matrices. It gives no per-key guarantee.

| Interface to the challenge table | Budget on each path | Absolute change in test acceptance |
| --- | --- | --- |
| [Classical reads](../proofs/Simulation44.lean) | $Q$ reads and $T$ attempts | At most $T(2Q+T)2^{-2280}$, hence below $2^{-2022}$ when both counts are at most $2^{128}$ |
| [Quantum reads](../proofs/Quantum44.lean) | At most $2^{128}$ attempts and $2^{129}$ reads plus attempts combined | At most $2^{-880}$ |

Every read used to decide the final verdict must be inside the test. Both bounds concern the change caused by replacing the signer. Neither includes finite-buffer failures or bounds the probability of winning against the simulator. The query counts are independent budgets, without any conversion to a number of logic gates.

### What remains for a forgery bound?

[The strong comparison for this mode](comparison-44.md) supplies a private log and an ordinary public client in the expanded experiment. It charges two structured-versus-uniform column tests, a digest event and a short systematic relation. The bound includes the final read and new signatures on previously signed frames. Finite-buffer exhaustion can be handled when it terminates the game. The [byte-query variant](comparison-44.md#finite-public-clients-and-byte-queries) uses finite auxiliary draws and bounds their cost. All five external risks remain unpriced. The [65-mode result](strong-comparison.md) has separate hypotheses and constants.

The proofs model arithmetic and idealized interfaces. They do not establish the distribution of seeded key generation, SHAKE as a random oracle, equivalence of every C operation, OpenSSL self-verification, system errors, timing or memory access. The C and Lean boundary tests compare all 33 widths with 45 and 46 skipped words and four challenge streams, including one that completes on the last byte.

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

[Codec44.lean](../proofs/Codec44.lean) checks capacities, field packing and payload recovery. [The implementation proof](implementation-44.md) connects successful arithmetic attempts to an ordinary verifier using the rounded public column. The [completion bound](completion.md) covers a fixed payload under a fresh expanded setup. With ideal finite buffers, the 425-byte profile has a lower bound of 19.754% by attempt 512. It is an average across setups, so individual keys can perform differently.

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
