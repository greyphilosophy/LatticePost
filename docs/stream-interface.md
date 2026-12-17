# Quantum queries to a shared ideal byte stream

**What changed?** A strategy can ask for a long prefix of a setup stream, obtain a signature, then read the same stream again at a different length. It can even superpose these requests with a challenge query. The previous [seeded theorem](seeded-proof.md) gave the strategy sampled coefficients. This extension gives it the rejected words, ignored bits and unused bytes as well.

[StreamComparison.comparison](../proofs/StreamComparison.lean) proves the following bound across all 33 profiles for one key and a new pair of frame and reconstructed commitment. Signing requests and the final submission are classical. Only successful attempts add a pair to the history. A rejection still consumes one trial. See the [strong comparison](strong-comparison.md) for new signatures at previously issued pairs. A fatal setup or signing error ends this experiment without a win.

$$
P_{\rm finite} \le P_{\rm ordinary} + 2D + C + 2^{-133}.
$$

The ordinary reader gets a seeded public key and makes **zero signing calls**. The decision term $D$ is the absolute gap of one paired Module-LWE test. It samples all auxiliary coins, conditional sampling tables and setup contexts **before** taking the gap. $C$ is the success of the constructed client that outputs distinct frames with the same digest. None of these three terms has a concrete hardness estimate here. The last term only pays for the setup and signing comparisons.

## Count the reads before using the bound

Let $r$ count outside mixed reads on a path, $v$ be one if the path submits and zero otherwise, and $T$ bound total signing attempts. The checked sufficient conditions are

$$
3r+v\le 2^{125},\qquad 2r\le 2^{60},\qquad T\le 2^{104}.
$$

In particular the mixed interface permits at most **$2^{59}$ outside reads** under this allocation. Even a public-only query pays the conservative price. [StreamRoute.routeState](../proofs/StreamRoute.lean) implements a read with two controlled setup probes and one challenge read. The three gates apply the mixing operation once and preserve the address and requested length. Exactly one stage applies the response operation on each basis coordinate. This gives equality of the complete state without observing the role. [StreamGame.scoreEq](../proofs/StreamGame.lean) lifts the equality to adaptive trees, including measurements and retries.

## Which bytes are shared?

[StreamView](../proofs/StreamView.lean) assigns one tape to each **typed** address. The output length selects a prefix. It never selects a new tape.

| Address | Prefix used internally | What a longer read reveals |
| --- | --- | --- |
| Root seed | 128 bytes split as 32, 64 and 32 | The same fields followed by the fixed suffix |
| Matrix seed and index | 341 little-endian words of 24 bits | All high bits, rejected and unused words, then the suffix starting at zero-based offset 1,023 |
| Short seed and index | 500 bytes, low nibble first | All 1,000 nibbles and the suffix |
| Digest and commitment | 48 bytes from the challenge table | The current challenge seed followed by the same suffix |
| Challenge seed | Eight sign bytes plus 248 index bytes for a signing attempt | The same expansion prefix and its continuation |
| Public key or framed message | 64 bytes at the appropriate hash input | The same digest and its continuation |
| Other input | No internal consumer | A fixed tape for that address |

[StreamTable.jointLaw](../proofs/StreamTable.lean) exchanges accepted digits with independent target digits simultaneously across all 30 matrix and 11 short polynomials for **every** seed. This exchange is its own inverse. For a short nibble $x\le8$, the stored digit $8-x$ represents the coefficient $4-x$. The matrix codec keeps the ignored top bit. If a prefix runs out, independent digits fill the missing positions in the comparison game. Only the prefixes actually used in setup must succeed in the finite game. Other cells remain queryable, including rare short prefixes. The experiment never conditions the whole table on successful generation.

[StreamGame.rawEq](../proofs/StreamGame.lean) derives the law of the completed game from raw prefix tables drawn first. The auxiliary function supplies tails, expansion prefixes and public hashes. The comparison permits any independent finite distribution of this auxiliary information, including a fixed choice. Ideal independent bytes are an additional premise for the numerical tail estimates.

## Fatal errors and normal rejections

A normal rejection takes the strategy's retry branch. A fatal error terminates the [finite game](../proofs/StreamFinite.lean) and scores zero. The verifier remains total. This distinction matters even if the application later discards the key.

[StreamMask](../proofs/StreamMask.lean) samples 1,325 independent 32-bit words. For the selected profile and source width $S$, it accepts words below $\lfloor 2^{32}/S\rfloor S$ and takes the first 1,280 accepted words modulo $S$. The proof swaps accepted residues while retaining the quotient. If enough words pass, the selected mask is exactly the ordered result of the finite draw. On failure the experiment stops. Dropping the stop condition and averaging the swap gives the ideal mask law. Applying this argument at each attempt proves $P_{\rm finite}\le P_{\rm completed}$ with no conditioning and no extra loss for this win convention.

**A separate question is how often a fatal error can happen.** A caller can query the expansion oracle before choosing a message. Multiplying a one-seed tail by the attempt count without accounting for that dependence would leave a gap.

1. [StreamMonitor](../proofs/StreamMonitor.lean) evaluates an internal event that scores one at the first bad challenge seed, before branching on acceptance or rejection. Its marker is local to the proof. The real strategy never receives it.
2. [StreamAlarm](../proofs/StreamAlarm.lean) applies the adaptive signing comparison to that test. With independent challenge seeds the event costs at most $T$ times the fraction of bad seeds for the fixed table. Moving back to the actual challenge table costs at most $2^{-918}$ after averaging the matrix.
3. [StreamOverflow](../proofs/StreamOverflow.lean) transfers that result to the raw seeded game while retaining the hidden setup entries. [StreamBall.numericOverflow](../proofs/StreamBall.lean) averages over a single table of independent 248-byte index strings, one per seed. The sign bytes and suffixes may remain fixed independently. The probability of any signing challenge overflow in the completed experiment is at most $T2^{-321}+2^{-918}$. This monitors all attempted frames, including those that would otherwise be rejected.

## Numerical checks

| Buffer | Necessary condition for failure | Lean bound per independent draw | Tighter integer check |
| --- | --- | --- | --- |
| Matrix polynomial | At least 86 rejected words in 341 | $2^{-582}$ | $2^{-586}$ |
| Short polynomial | At least 745 rejected nibbles in 1,000 | $2^{-280}$ | $2^{-285}$ |
| Mask, all 33 profiles | At least 46 rejected words in 1,325 | $2^{-309}$ | $2^{-317}$ |
| Challenge at a fresh seed | At least 200 index bytes above 207 in 248 | $2^{-321}$ | $2^{-325}$ |

[StreamMoment](../proofs/StreamMoment.lean) factors the exponential moment of a count $J$ on uniform tuples. For $n$ draws from $b$ symbols, at most $a$ marked symbols and integer $r>1$, it suffices to check $(b+a(r-1))^n 2^s\le b^n r^k$ to bound $\Pr[J\ge k]$ by $2^{-s}$. [StreamBuffers](../proofs/StreamBuffers.lean) specializes this to the three word samplers. The challenge fold accepts any byte at most 207 while incomplete, so fewer than 49 successes implies at least 200 marked bytes. [Independent tests](../tests/stream_interface.py) check the tighter binomial sums, prefix encodings, mixed gates, boundary failures and the reference challenge calculation.

A **separate union bound** for coupling up to the first exception gives

$$
30\cdot2^{-582}+11\cdot2^{-280}+T(2^{-309}+2^{-321})+2^{-918}<2^{-204}
\quad (T\le 2^{104}).
$$

This last aggregation uses independent ideal setup and trial draws and the adaptive challenge estimate. Python checks its arithmetic. Lean proves the per-buffer results, the adaptive challenge estimate and the fail-closed comparison. It does not yet prove a single coupling for a caller that continues after observing a fatal error. The 500-byte short sampler is a model budget. The C reference obtains key material from OpenSSL. A normal attempt-limit exhaustion is a different event and can be frequent for large payloads.

## Remaining boundaries

The [wire-format extension](wire-proof.md) now proves total dispatch for every pair of SHAKE variant and input string. It checks all profile capacities, conversion to and from canonical frames, signature parsing and recovery at the specified tag. It transfers the bound above to arbitrary raw input queries. The C reference and provider still require a correspondence proof.

The model does not price coherent implementation of the large tables, replace SHAKE or a real random generator by ideal draws, bound digest collisions numerically, or cover timing, faults and key handling. Read the [production assessment](production.md) before interpreting the error terms. Run `sh proofs/check.sh` and `python3 tests/stream_interface.py` from the repository root.
