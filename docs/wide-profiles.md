# Larger payloads and long signing runs

**Allowing more attempts preserves the conditional classical reductions under a hard total budget.** This holds even when the caller sees each generic rejection, switches profiles and stops early. The reductions still require computational hardness assumptions. They give no security rating for the JavaScript signer.

For an experiment, 640 bytes is a useful first step. At 800–873 bytes the model permits long jobs, but their completion times are projections. At 1,440 bytes even a trillion attempts have negligible odds under this sampler. All these profiles use the 3,309-byte signature layout from [FIPS 204, Table 2](https://doi.org/10.6028/NIST.FIPS.204). The mask generation differs from Algorithm 7. The [C reference](../reference/README.md) implements all 33 sizes with explicit budgets. It has verified a 640-byte round trip. Its largest sizes exercise the codec and exhaustion behavior. The [JavaScript driver](../ML-DSA-65-intervals.mjs) still supports 160, 320 and 413 bytes and stops after 512 attempts.

## What changes with payload size?

The [quantum comparison](quantum-forgery.md) verifies the expanded-key reduction for these profiles with quantum challenge queries. The figures in this document use the classical model.

Use all even radices $k$ from 2 through 64, plus 512 as a stress case. These 33 choices cover the earlier profiles, intermediate sizes, the time estimates and the nine-bit example. For each of 1,280 response coefficients, reserve one of $k$ disjoint intervals. Keep the full 196-unit expansion at each end.

$$
B=\lfloor\log_{256}(k^{1280})\rfloor,\qquad
W=\lfloor524091/(k/2)\rfloor,\qquad S=W+392.
$$

Here $B$ is the number of whole payload bytes, $W$ the response width and $S$ the mask width. A larger payload leaves fewer choices for each coefficient. The last column gives the interval pass probability $g=(W/S)^{1280}$ in the independent-challenge game, **before** the residual and hint checks.

| Bytes | Radix | Response width | Mask width | Approximate $-\log_2 g$ |
| ---: | ---: | ---: | ---: | ---: |
| 413 | 6 | 174697 | 175089 | 4.14 |
| 640 | 16 | 65511 | 65903 | 11.02 |
| 800 | 32 | 32755 | 33147 | 21.97 |
| 813 | 34 | 30828 | 31220 | 23.33 |
| 827 | 36 | 29116 | 29508 | 24.70 |
| 839 | 38 | 27583 | 27975 | 26.06 |
| 851 | 40 | 26204 | 26596 | 27.42 |
| 862 | 42 | 24956 | 25348 | 28.78 |
| 873 | 44 | 23822 | 24214 | 30.14 |
| 960 | 64 | 16377 | 16769 | 43.68 |
| 1440 | 512 | 2047 | 2439 | 323.56 |

### What the recipient checks

The [original frame](security-proof.md#1-model-and-security-games) includes a one-byte profile tag in the signed input. For this analysis preserve tags 1, 2 and 6 for radices 2, 4 and 6. Use the radix itself from 8 through 64 and reserve 255 for radix 512. These are proposed assignments. The recipient needs the profile and a trusted public key. An external tag, if transmitted, adds one byte outside the signature.

Represent the little-endian payload integer by exactly 1,280 digits, least significant first. For digit $j$, put $u=j-k/2$ and start the interval at $uW+\mathbf 1_{u\ge0}$. The two halves exclude zero. The largest accepted magnitude is $(k/2)W\le524091$. Given an accepted coefficient $z$, the digit is $\lfloor(z-\mathbf 1_{z>0})/W\rfloor+k/2$. Reject gaps, out-of-range digits and reconstructed integers at least $256^B$. Never truncate high digits. Radix 512 requires nine-bit digits and would overflow the driver's byte array. Verify the recovered frame before releasing any data.

The SHAKE256 digest input has $103+B$ bytes. For all 33 sizes this is distinct from 34, 48, 66, 832 and 1952, the other modeled input lengths. **A variable-length extension needs care.** With 729 raw payload bytes this input would have length 832, the challenge input length. The current proof of oracle separation by length would fail. For shorter application messages one option is to sign an explicit length and canonical padding inside a fixed profile, checking both on recovery and counting their bytes against capacity. The model here uses fixed sizes only.

## What an observer can learn from retries

Use the [classical expanded-key experiment](security-proof.md#1-model-and-security-games) with one key, a uniform expanded matrix, fresh independent uniform masks, exact arithmetic and a programmable random oracle for challenge seeds. Count at most $Q$ outside challenge reads including final verification. Bound the **total** attempts across all calls by $T$ on every execution path. A per-call cap $L$ and at most $q_S$ calls give $T=Lq_S$. Different caps, early stopping and changing profiles between attempts are allowed. Count failed calls and resumed jobs too.

1. **Fixed functions.** For a fixed message and key each feasible triple has one source mask, $y=z-cs_1$. The bound on $cs_1$ is still 196. Feasibility depends only on the public data and the full relation $t$ by [Lemma 1](security-proof.md#2-exact-identities-even-with-fixed-hashes). With $N$ feasible triples, $p=N/S^{1280}$, and fresh coins, returning a particular feasible triple on try $i$ has probability $(1-p)^{i-1}/S^{1280}$. Exhausting $L$ tries has probability $(1-p)^L$. Thus even repeated counts need not be independent of the key. The full relation contains more information than the published rounded column.
2. **Independent seeds.** For each seed, rotating the offsets by the bounded shift permutes all $S$ choices per coordinate. Each accepted response has the same mass after the rotation. The simulator sees the full $t$ and uses the original residual and hint checks. Rejections have one observable result and leave the oracle unchanged. The simulator writes its seed only on success. This equality holds for each attempt, so an adaptive caller can decide what to do after each reply.
3. **Changing the oracle.** The [rank argument](security-proof.md#4-a-point-mass-bound-uniform-over-messages) applies to every width. Translations cancel in the difference of two draws. The worst point mass squared is bounded by the sum of the 33 proximity probabilities, even for a profile chosen after seeing the matrix. Using $S_{\min}=2439$ and $p_0=1047553/8380417$ gives

$$
\mathbb E_A\max_{m,w}\Pr_y[D(Ay)=w]
\le \sqrt{33(p_0^6+2439^{-5})^{256}} < 2^{-2301}.
$$

The three-profile bound was $2^{-2303}$. Both estimates concern the draw **before rejection** and average over setup. There is no division by the rare success probability. The [classical hybrid](security-proof.md#5-the-simulation-theorem-and-its-classical-proof) now gives an additive difference of at most

$$
\delta=\min\{1,T(2Q+T)2^{-2301}\}.
$$

This controls observable events in the bounded experiment. Selecting only successful runs after the fact can change a conditional probability. A service that retries without a limit needs a separate tail argument.

## Key recovery and forgery

The [Lean proofs](../proofs/README.md#larger-payloads-and-global-attempt-budgets) give these classical bounds in the expanded model.

$$
\begin{aligned}
P_{\rm recover} &\le \delta+D_{\rm key}+9^{2816}/8380417^{1536},\\
P_{\rm forge} &\le \delta+D_{\rm forge}+P_{\rm coll}+P_{\rm ST}.
\end{aligned}
$$

Each $D$ is the advantage of its own decision test distinguishing $t=As_1+s_2$ from a uniform column. Both tests run the same strategy with the public simulator. For a given matrix, at most $9^{2816}$ of the $8380417^{1536}$ possible relations have a short witness. This bounds recovery of an equivalent short pair, including recovery of the true $s_1$. It does not rule out learning individual bits.

For forgery the game records every attempted frame, even if the caller cancels after a rejection. A win must concern a fresh frame. On a uniform input, a digest matching an earlier frame gives a collision. Otherwise the final verification point was never overwritten. [Section 7](security-proof.md#7-from-simulation-to-key-recovery-and-forgery-bounds) gives the same seed-based self-target equation with norm bound 724481. This uses the ordinary verification bounds and requires no knowledge of how a forged signature was produced. The expanded experiment allows all symbol words. A canonical byte-level strategy can be represented by restricting its choices and extending the digest arbitrarily to unused words. The Lean game checks the claimed word against the response and proves uniqueness for the chosen profile.

**The cost of the reductions matters.** A direct simulation may spend up to $T$ attempts, with message handling, public arithmetic, random sampling, lookup and verification charged separately. Earlier computational hypotheses at smaller costs cannot simply be reused. The paper arguments for the ordinary-verifier comparison and the classical fork use the same fresh-digest and verification identities with this new $\delta$ and updated costs. The fork still uses two runs and the relaxed norm 1448962. Their existing end-to-end Lean statements cover the original profiles. The [quantum forgery theorem](quantum-forgery.md) covers all 33 profiles under its own caps and signing bound. It uses the ordinary verifier and a single decision test without replay.

## Stress test for the remaining terms

Take $Q\le2^{64}$ and $T\le2^{104}$, for example at most $2^{64}$ jobs of at most $2^{40}$ attempts each. These are deliberately large accounting examples. They are neither recommended operating limits nor expected workloads.

| Term | Upper bound | Assumptions |
| --- | ---: | --- |
| Classical simulation | $2^{-2092}$ | Expanded matrix and ideal challenge oracle |
| Short witness on uniform input | $2^{-26399}$ | Counting only |
| Digest collision | $2^{-303}$ | Independent ideal 512-bit digest with at most $2^{105}$ total evaluations, including candidate inputs |
| Seed-to-polynomial comparison | $2^{-215}$ | Optional direct route, ideal query-only expansion with at most $T+2^{64}+1$ calls |
| Finite buffers combined | $2^{-212}$ | Extra ideal streams and event test from the seeded appendix |
| Hidden key expansion and buffers together | $2^{-191}$ | Same appendix with at most $2^{64}$ outside secret-expansion and root calls |

The [finite-buffer calculation](seeded-model.md#finite-random-buffers) still uses the 1,325-word draw. The largest $2^{32}\bmod S$ is 500492, at radix 2. Binomial tails increase with rejection probability, so the old per-attempt mask bound survives. Combined buffer cost is at most $T2^{-317}+30\cdot2^{-586}+11\cdot2^{-285}+\delta+T2^{-325}$. This includes a second simulation charge for the challenge overflow event.

For the [optional direct route](security-budget.md#a-direct-alternative-with-visible-seeds), use $f\le T+2^{64}+1$ and charge $(Qf+Q(Q-1)/2)/2^{384}$. In that expanded, ideal model, bounds of $2^{-131}$ each on the MLWE advantage and polynomial self-target success at the **new costs** would suffice for a $2^{-128}$ forgery probability target. Both are open assumptions. The rows concern different experiments. The direct route assumes query-only access to the expansion oracle, while raw stream access needs its own comparison. The table establishes no work factor.

## When to stop trying

For a designated job with at most $L$ attempts at one profile, the chance of returning a signature is at most $\min(1,Lg+\delta)$ in the expanded classical game. In the simulator each reached trial passes the interval check with conditional probability $g$. A union bound works even for adaptive stopping. Apply the simulation theorem once to the observable event of job success, charging the full history in $\delta$. This is an unconditional bound for a designated job, averaged over setup. It gives no guarantee conditional on a particular observed key or transcript.

| Attempts available to the job | 960 bytes | 1,440 bytes |
| ---: | ---: | ---: |
| $2^{34}$ | below 0.122% | below $2^{-289}$ |
| $2^{40}$ | below 7.8% | below $2^{-283}$ |

At 873 bytes the same bound becomes uninformative at $2^{34}$ attempts. If each independent trial instead succeeds with probability $0.30g$, the 90% quantile would be about 9.08 billion attempts. The 30% estimate comes from the [smaller profiles](../README.md#comparing-320-and-413-bytes). That extrapolation alone gives no lower bound. A [separate proof](completion.md) gives a conservative lower bound averaged over expanded setups, including at 873 bytes.

For experiments, pick a hard attempt budget before work starts and charge all workers, restarts, abandoned attempts and successes to the same key. A counter can expose completed generic attempts. The proof permits stopping based on those replies and independent public information. Elapsed time, progress tied to private checks, scheduling by fastest completion, faults, reused masks, cloned random state and disclosure of rejected samples are outside it. The current JavaScript driver branches early on secret-dependent calculations. Use disposable keys only.

Run `sh proofs/check.sh` and `python tests/wide_profiles.py` for the new checks. The latter uses exact integers and rational probabilities. Neither run measures signing speed or generates a wide signature.
