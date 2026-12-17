# Appendix. Ideal seeded expansion and finite draws

This appendix gives a limited transfer of [Theorems 2 and 3](security-proof.md) to seeded key generation. It makes the extra oracle assumptions explicit. It does not establish that SHAKE behaves ideally or verify Node, OpenSSL or the JavaScript runtime.

## Ideal key generation

**Machine-checked forgery result.** The [seeded proof guide](seeded-proof.md) covers the exact joint distribution, a coherent adaptive hidden-query estimate, and the one-way comparison to ordinary public-key-only forgery. The main theorem uses separate ideal tables and a combined read cap. The [typed stream extension](stream-interface.md) proves an additional comparison with coherent access to raw prefixes and explicit finite aborts. The key-recovery argument and the tighter paper estimates below remain separate.

The [hidden-query argument](quantum-comparison.md#2-removing-the-hidden-setup-entries) gives a second quantum estimate under disjoint prefix access. Remove the root override before the short-vector override. The signer must use the sampled data directly and keep both hidden addresses private. The simpler hybrid below remains a valid alternative.

Give the adversary access to the following independent random functions, separate from the challenge oracle. Their domains correspond to [FIPS 204 algorithms 6, 30–33](https://doi.org/10.6028/NIST.FIPS.204).

1. A root function on the 32-byte secret seed $\xi$ with fixed suffix `06 05` returns independent uniform strings $(\rho,\rho',K)$ of lengths 32, 64 and 32 bytes.
2. The public matrix function at $\rho$ returns a uniform $A\in R^{6\times5}$, equivalently its invertible NTT representation. Entries may be requested individually.
3. The small-vector function at $\rho'$ returns the eleven independent uniform small polynomials for $(s_1,s_2)$. Here too the index can be part of the input.

Sample $\xi$ uniformly, use the indicated outputs and send $(\rho,t_1)$ in encoded form. The signer uses independent mask coins as in the main theorem. It never uses $K$ or the two secret seeds again. Count up to $q_K$ **outside** calls to the root or small-vector functions, including controlled calls. There is no other access to the key-generation coins. The corresponding reductions have the same independent background oracles and the resources needed for the lookups below.

**Corollary.** Add at most $q_K p$ to the classical bounds, or $2q_K\sqrt p$ to the quantum bounds, with $p=2^{-256}+2^{-512}$. Cap probabilities at one.

**Proof.** Draw $\xi,\rho,\rho',K,A,s_1,s_2$ jointly independently in the prescribed distributions. Start with independent random tables. Replace the public matrix answer at $\rho$ with $A$, the root answer at $\xi$ with $(\rho,\rho',K)$, and the eleven small-polynomial answers at $\rho'$ with $(s_1,s_2)$. The joint law is exactly ideal seeded generation. This follows by exposing the original random tables in key-generation order, since each successive function was independent. Use the sampled key data directly for all internal computations.

Compare with a reference execution retaining **only the public matrix replacement**. In this execution $\xi$ and $\rho'$ are unused and independent of the entire reference process, including all its query states. At any classical reference query the probability of touching a removed entry is at most $p$. The eleven indices share a hidden prefix, so one query guesses at most one such prefix. A union bound proves the classical claim. For quantum queries, the expected squared query amplitude on the removed entries is at most $p$ for each reference query. The same unitary telescoping argument as in section 6 gives the second bound. No programming occurs after the adversary starts in this comparison.

The reference is the expanded-key experiment wrapped in a public matrix lookup. Given the supplied $A$ and label, the wrapper answers at $\rho$ by table override and elsewhere from the independent matrix function. It can do so coherently, with two background queries at most per lookup. This works even if the caller never sees the expanded matrix directly. The remaining tables are independent. This proves the claim. $\square$

### Relating the function interfaces to ideal byte streams

[SeedBytes.lean](../proofs/SeedBytes.lean) verifies the distribution of the entire 128-byte root output table after parsing. [SeedWords.lean](../proofs/SeedWords.lean) checks the conditional swap for one finite polynomial prefix, preserving all rejected draws. If the prefix ends early, its formal completion uses independent digits. The [joint law](../proofs/StreamTable.lean) composes all these swaps. [StreamComparison](../proofs/StreamComparison.lean) applies the comparison to a shared typed interface and ends the game on a fatal buffer failure. Its conservative counters and buffer bounds are given in the [stream guide](stream-interface.md).

For the matrix and short-polynomial expansions, one can also give access to the underlying independent ideal streams. At the public matrix entries simulate each named stream conditioned on the required uniform NTT coefficients. Draw ordinary 24-bit words. Keep the high bit and the accept/reject pattern of the low 23 bits, replacing the accepted low parts in order by the required coefficients until 256 have been used. Preserve rejected words and generate the rest normally. Given the pattern, each replaced value originally had the independent uniform law on $[0,q-1]$. Mixing over the uniform matrix therefore gives the original joint law. Store the conditional prefix once and reuse it for all queries.

At a hidden small-polynomial entry the analogous construction retains rejected nibbles and replaces accepted nibbles by $4-s$ for the requested coefficient $s$. The joint-law argument is identical. At the root, replace only the first 128 bytes. Removing the hidden replacements affects only the same hidden input prefixes as before. Treat streams as consistent prefixes up to the adversary's finite output budget, extending as needed for honest generation. Sampling the finitely many replacement prefixes takes expected polynomial time. The quantum wrapper uses a reversible lookup of those classical prefixes. Other input domains remain independent. This argument concerns the key-generation roles only.

## Finite random buffers

The following are tighter integer checks under ideal draws. [StreamBuffers](../proofs/StreamBuffers.lean) proves conservative per-buffer bounds in Lean. The 512-attempt cap in the original simulation limits normal retries.

| Location | A sufficient bad event for one draw | Upper bound |
| --- | --- | --- |
| `sampleMask` | At least 46 rejected words among 1,325 uniform 32-bit words | $2^{-317}$ per attempt |
| Matrix polynomial | Fewer than 256 accepted low parts among 341 words | $2^{-586}$ per polynomial |
| Small polynomial | Fewer than 256 accepted nibbles among 1,000 | $2^{-285}$ per polynomial |

For a mask width $S$ the rejection probability per word is $(2^{32}\bmod S)/2^{32}$. Each accepted residue modulo $S$ is uniform and independent of the rejection pattern. The matrix rejection probability is $(2^{23}-q)/2^{23}$ and the nibble rejection probability is $7/16$. The [integer checks](../tests/stream_interface.py) evaluate the binomial tails for all 33 profiles without floating-point arithmetic. Coupling to unbounded draws costs at most $T 2^{-317}+30\cdot 2^{-586}+11\cdot 2^{-285}$ for these three buffers combined, including a bad setup as an event. This is an unconditional experiment, without postselecting successful setups.

### Signing challenge expansion

For the checked version, [StreamBall.numericOverflow](../proofs/StreamBall.lean) bounds the first signing challenge overflow in the raw seeded game by $T2^{-321}+2^{-918}$, with a single shared table of independent index bytes. The following argument uses the tighter tail in the reference experiment.

Take the public challenge-expansion function from an independent ideal XOF. Retain an unbounded, total verifier map $F$ almost surely. A public predicate $\mathrm{bad}(C)$ says whether the signer's 256-byte budget would run out. This auxiliary predicate may be correlated with $F$, and both are independent of $H$.

At a uniform independent seed, after eight sign bytes there are 248 index bytes. Each next draw while incomplete rejects with probability at most $48/256$. Failing to fill 49 positions requires at least 200 rejections, hence has probability bounded by the corresponding binomial upper tail, below $2^{-325}$. This calculation alone would not cover adaptively influenced seed values in real signing.

To bound the event of any signing overflow, run an **event test** that stops and returns one immediately at the first bad seed in any signing attempt, returning zero if none occurs. Apply the section 5 or 6 hybrids to this test in the expanded-key reference experiment. At the switched slot the first change still reads a seed and can evaluate the predicate. In the second change a bad seed fixes the outcome immediately, so discarding its write has zero cost. On every ordinary rejection the same forced-rejection comparison applies. In the independent-seed game one can pre-draw all $T$ seeds independently of the expansion oracle and test for a bad seed even on attempts that would miss the box. A union bound gives

$$
\Pr[\text{any signing overflow in the reference}]\le
\Delta_{\rm sim}+T 2^{-325}.
$$

Thus under these idealizations one may add this extra term to the three buffer costs and the seeded-key loss when comparing finite signing with the main security games. Couple the two signers until the first exception in the reference, after which even arbitrary exception handling costs at most the event probability. For clarity, first couple finite setup to unbounded seeded setup and charge the matrix and small-polynomial tails. Next remove the hidden overrides with the same finite signer on both sides, using the already sampled key data. Internal setup never consults the reference tables at a removed address. Finally compare finite and unbounded signing in the reference experiment. If exposing a raw 832-byte-input XOF interface, use the first 48 output bytes as $H$, answer longer requests with a consistent independent tail and count the underlying queries against $q_H$. The verifier remains total, and this does not bound exhaustion for arbitrary third-party calls to a bounded challenge routine. No bound here certifies the runtime implementation.
