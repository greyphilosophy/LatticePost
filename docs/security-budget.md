# Can the classical bound support 128 bits?

**The current proof does not establish 128-bit security.** The ordinary Module-SIS route loses too much for the published cost estimates alone to settle this. We have no evidence here of a forgery at any particular cost.

Two tests answer different questions. A small probability at one query cap is a useful check on the proof. A claim about work requires a model of cost and a success bound for every algorithm within that budget. The examples below are single-key and classical. [FIPS 204 §4](https://doi.org/10.6028/NIST.FIPS.204) describes security categories for the standardized algorithms. None transfers automatically to this experiment.

## Which Module-SIS problem?

[Section 8](security-proof.md#8-classical-alternative-with-an-ordinary-module-kernel-problem) uses a uniform $B$ of size $6\times6$ over $\mathbb F_{8380417}[X]/(X^{256}+1)$. The equation is $[I_6\mid B]v=0$ with $v\ne0$ and $\|v\|_\infty\le1{,}448{,}962$. This gives 1,536 scalar equations in 3,072 coefficients. The rotations within each block are related. An independent random scalar matrix would be a different distribution.

The [extraction proof](../proofs/Kernel.lean) also certifies that the last polynomial is nonzero modulo $q$. A hardness bound for **all** short nonzero solutions would cover this solver. A cost estimate for finding some short vector need not predict the cost of obtaining this particular kind of output.

Compare the [Dilithium Round 3 specification, v3.1](https://pq-crystals.org/dilithium/data/dilithium-specification-round3-20210208.pdf). Its middle parameter set has $k=6$, $\ell=5$, $\tau=49$, $\gamma_1=524288$, $\gamma_2=261888$, $\beta=196$, $d=13$. Equations (7) and (8) give

$$
\zeta=\max(524288-196,2\cdot261888+1+4096\cdot49)=724481,
\qquad
\zeta'=\max(2(524288-196),4\cdot261888+2)=1048184.
$$

| Published comparison | Nonidentity block | Infinity bound | Classical Core-SVP exponent |
| --- | --- | ---: | ---: |
| Table 1, fresh-message SIS estimate | $6\times6$ | $\zeta=724481$ | 186 |
| Table 1, strong-unforgeability SIS estimate | $6\times5$ | $\zeta'=1048184$ | 176 |
| §6.4, allowing for subtraction in a fork | $6\times6$ | $2\zeta=1448962$ | **172** |

The last row matches our relaxed kernel parameters. The other two numbers answer different questions. Table 1 also gives **182** for classical Core-SVP on the corresponding Module-LWE side, with a $6\times5$ matrix and coefficients uniform on $[-4,4]$. These are historical heuristic work estimates in a particular cost model (§§C.1–C.3). They are neither lower bounds on all algorithms nor probabilities, and they do not price the implementation or its auxiliary oracles.

## A fixed probability target

In the expanded-key model of [§§5–8.2](security-proof.md), let $Q=q_H+1$ include verification and $T=512q_S$ include exhausted calls. For an independent uniform challenge expansion, $D=2^{49}\binom{256}{49}$. The forgery bound is at most

$$
\underbrace{T(2Q+T)2^{-2303}}_{\text{simulation}}
+D_{\rm MLWE}+P_{\rm coll}
+\underbrace{Q(1+2^{-22})/D}_{\text{challenge}}
+\sqrt{Q P_{\rm SIS}}.
$$

Here $P_{\rm SIS}$ is the average success of the **two-run** solver, including its shared settings and separate base tables. To keep the square-root term at most $s$, the exact condition is $P_{\rm SIS}\le s^2/Q$. The table gives the maximum permitted solver probability for that term alone.

| $Q$ | Entire $2^{-128}$ target | Half the target |
| ---: | ---: | ---: |
| $1$ | $2^{-256}$ | $2^{-258}$ |
| $2^{32}$ | $2^{-288}$ | $2^{-290}$ |
| $2^{64}$ | $2^{-320}$ | $2^{-322}$ |

For a complete sufficient allocation, reserve $2^{-131}$ each for simulation, Module-LWE, digest collision and the challenge term. This leaves $2^{-129}$ for the square root. For $Q,q_S\le2^{64}$ the simulation term is below $2^{-2156}$ and the challenge term below $2^{-161}$. Under a separate independent ideal 512-bit digest, at most $r\le2^{64}$ distinct evaluations give collision probability at most $r(r-1)/2^{513}<2^{-385}$. Include all internal and final evaluations and any proposed collision inputs in $r$. For a fixed digest the collision bound remains a computational assumption.

The missing hypotheses at the upper endpoint are $D_{\rm MLWE}\le2^{-131}$ and $P_{\rm SIS}\le2^{-322}$ at the actual reduction costs. The [key-recovery bound](security-proof.md#7-from-simulation-to-key-recovery-and-forgery-bounds) has no SIS, digest or challenge term. Its counting term is below $2^{-26399}$ and the relevant Module-LWE test is different.

The probability test has a limit even with perfect computational assumptions. Every expansion has maximum output mass at least $1/D$, so at $Q\ge2^{98}$ the additive charge in §8.1 alone exceeds $2^{-128}$. This is a limit of that bound.

## A fixed work target

As an illustrative test, ask whether the bound can keep success at most $1/2$ through $W=2^{128}$ work units. For a strict inequality take slack in one term. Reserve $1/16$ apiece for the same four terms. The square root may use $1/4$, so we need $P_{\rm SIS}\le1/(16Q)$. This is a **different** requirement from the previous table.

Let $U$ be an upper bound on charged solver work, including replay, up to two sets of $T$ simulation attempts, oracle handling and verification. Suppose for illustration we had a bound $P_{\rm SIS}(U)\le U/2^b$ in a common unit of work. This is an extra time-success assumption. The reservation is covered when $2^b\ge16QU$. Take $U=2^{129}$ as a favorable two-run example that ignores extra costs.

| $Q$ | Required $P_{\rm SIS}$ at most | Sufficient $b$ for this allocation |
| ---: | ---: | ---: |
| $2^{32}$ | $2^{-36}$ | 165 |
| $2^{39}$ | $2^{-43}$ | 172 |
| $2^{64}$ | $2^{-68}$ | 197 |
| $2^{128}$ | $2^{-132}$ | 261 |

Even **assuming** $b=172$ would give only $P_{\rm SIS}\le2^{-43}$ here. This covers the chosen allocation through $Q=2^{39}$. At $Q=2^{64}$ the square-root bound already exceeds one. Giving the entire $1/2$ to SIS would only save two bits in $b$. The dependence on $Q$ matters whenever queries can scale with work. Increasing $U$ by a factor of two costs another bit in this test.

Under the same illustrative linear model, $D_{\rm MLWE}(U_L)\le U_L/2^{b_L}$ with $U_L=2^{129}$ would require $b_L\ge133$ for its $1/16$ allocation. Neither this model nor the runtime caps follow from the Lean counts. In particular, a typical cost for one known method does not upper-bound success on a small fraction of random instances. Halving a cost exponent because of the square root would have no justification.

[Lean verifies the two conditional probability statements](../proofs/README.md#conditional-security-budgets) against the actual game counts. It leaves the Module-LWE, digest and Module-SIS hypotheses explicit. The [arithmetic tests](../tests/proof_checks.py) check these thresholds exactly. They do not estimate the lattice problems.

## A direct alternative with visible seeds

The [§7 reduction](security-proof.md#7-from-simulation-to-key-recovery-and-forgery-bounds) already avoids the square root if we assume hardness of **seed-based** SelfTargetMSIS. Can we instead state the assumption with a random oracle that returns a challenge polynomial directly?

There is a classical argument when $H$ and $F$ are independent ideal functions and the solver sees them **only by queries**. Let $Q$ bound seed-oracle reads, including the final check, and let $f$ bound separate expansion calls, including those by the simulation and verification. The solver may expand any seed at any time. Its initial state must be independent of both tables. All other randomness, the matrix and independent oracles can be fixed for this argument and averaged afterward.

Let $J$ be a uniform oracle into signed weight-49 polynomials and let $P_{\rm poly}$ denote the resulting solver's success against the polynomial-output self-target problem of [Dilithium §6.1](https://pq-crystals.org/dilithium/data/dilithium-specification-round3-20210208.pdf#page=24), with $6\times6$ nonidentity block and bound $724481$. Use the input $(\mu,\alpha w)$ for $J$ when simulating $x=(\mu,w)$. This relabeling is injective since the sixteen multiples of $\alpha$ are distinct modulo $q$ and the digest has fixed length. The §7 identity ensures that $\alpha w$ is precisely the required syndrome. Restricting this solver to those inputs is allowed in the larger self-target game.

1. Answer a repeated $H$ input with its stored seed. On a **new** $x$, sample a uniform 384-bit seed $s$. Abort if any expansion has already been assigned to $s$. Otherwise record $H(x)=s$ and assign $F(s)=J(\mu,\alpha w)$.
2. Answer expansion calls from the cache, independently sampling and caching a uniform signed polynomial for any unseen seed. A caller may ask for $F$ before seeing any $H$ output.
3. Check the winning input under the base oracle, adding a final read if necessary. On a successful path without an abort the cached challenge is the required $J$ reply. Preserve the §7 vector and digest unchanged.

In the original experiment we may sample $F(s)$ on first seeing $s$, even if that value is still hidden. Before the first abort the two transcript laws agree. On the $i$th fresh base read at most $f+i-1$ seeds are occupied. A union bound **before** conditioning on success gives

$$
P_{\rm ST}\le P_{\rm poly}+
\frac{Q f+Q(Q-1)/2}{2^{384}}.
$$

Use this **instead of** §8 in Theorem 3. There is no replay, doubled norm or §8 peak charge in this route. The additional loss is below $2^{-255}$ for $Q,f\le2^{64}$ and below $2^{-127}$ for $Q,f\le2^{128}$. Even allowing $f=2^{138}$ at $Q=2^{128}$ gives less than $2^{-117}$, small compared with a constant success target. The solver still pays for the tables, sampling and all calls.

[Lean now verifies the complete substitution into §7](../proofs/README.md#direct-classical-forgery-bound) for strategies restricted to this interface. The solver queries the direct oracle at an injective label, checks the actual syndrome of the returned short vector and preserves the digest. It also handles the verifier's possibly programmed view. The unrestricted formal games in §§7–8 can give a strategy the **entire** sampled expansion up front. The direct bound excludes such strategies, correlated advice, quantum queries, a concrete fixed SHAKE expansion and access to correlated sampler internals.

### Two conditional results

Count separate calls to $F$ by the solver, including the adversary, simulation and verification. Reserve at most $q_F + 512q_S + 1$ slots if the adversary has $q_F$ outside expansion calls. Charging 512 for every signing request covers all attempts even when the signer stops early. The caps below allow $q_F$ as large as the displayed limit on $Q$. The extra charge is below $2^{-245}$ in the first row and $2^{-117}$ in the second.

| $Q,q_S$ each at most | Total $f$ at most | MLWE and digest each at most | Required $P_{\rm poly}$ at most | Forgery at most |
| ---: | ---: | ---: | ---: | ---: |
| $2^{64}$ | $2^{74}$ | $2^{-131}$ | $2^{-129}$ | $2^{-128}$ |
| $2^{128}$ | $2^{138}$ | $1/16$ | $1/4$ | $1/2$ |

[DirectBudget.lean](../proofs/DirectBudget.lean) verifies both implications. With the independent ideal digest and $r\le2^{128}$, the second row's simulation and digest charges are below $2^{-2028}$ and $2^{-257}$ respectively. There is substantial slack for those terms. The remaining computational assumptions concern the one-run Module-LWE test and the polynomial self-target solver. In particular, at the larger query cap the direct proof requires a bound of $1/4$ for a **different problem** from the two-run SIS problem that needed $2^{-132}$. The numbers cannot be compared as costs of solving the same problem.

Under the illustrative linear success assumptions, a reduction costing $2^{128+x}$ units would need exponents $132+x$ for Module-LWE and $130+x$ for SelfTargetMSIS to meet the second row's allocations. A one-bit overhead gives 133 and 131. A ten-bit overhead gives 142 and 140. The work of verification, up to $512q_S$ simulation attempts, sampling, arithmetic and table maintenance must all be included in any defensible upper bound on cost. The proof supplies no particular $x$. The 186 in Table 1 is an SIS comparison. [Wang et al.](https://eprint.iacr.org/2022/1601) discuss why the concrete costs of SelfTargetMSIS and MSIS need separate treatment.

### Does a published reduction discharge the assumption?

[Jackson, Miller and Wang, Theorem 2 and §4.1](https://eprint.iacr.org/2023/1968.pdf#page=8) derive a quantum random-oracle reduction for suitable parameters. A necessary premise is

$$
2\gamma\eta' n(m+k)<\lfloor q/32\rfloor,
$$

where $\eta'$ is the auxiliary Module-LWE noise bound. Here the polynomial degree is 256, the two blocks have six columns each, and the direct radius is 724481. Even $\eta'=1$ gives $4{,}451{,}211{,}264$ on the left and $261{,}888$ on the right. With these dimensions and modulus, the premise forces an integer radius of at most **42** for any positive integer $\eta'$. Zero noise would not supply a meaningful hardness assumption.

Lean checks the arithmetic in `parameterCheck` and `radiusLimit`. The external theorem itself is outside the formalization. This rules out that particular transfer at our parameters. It gives no evidence of an efficient forgery and does not turn the classical seed comparison into a quantum proof.

The [independent SelfTargetMSIS assessment](self-target.md) compares the published cost models, rules out a proof from query counts alone and bounds success for lists of responses fixed before each fresh oracle reply. The direct reduction does not supply such a list bound.

## Using an ordinary forgery bound instead

The [ordinary comparison](ordinary-comparison.md) avoids a separate numerical assumption on SelfTargetMSIS if an ordinary key-only forgery bound is available at the reader's cost. At the larger query cap, success of at least one half and a digest collision probability at most 1/16 imply either ordinary forgery success of at least 1/4 or a paired MLWE distinguishing advantage of at least 1/16. The ordinary reader has no signing oracle. Both tests pay for the underlying adversary and a local signing simulation.

## Optional seeded and buffer losses

For the additional idealizations of the [seeded-model appendix](seeded-model.md), add

$$
q_K(2^{-256}+2^{-512})+T2^{-317}+30\cdot2^{-586}+11\cdot2^{-285}
+\Delta_{\rm sim}+T2^{-325}.
$$

The second simulation charge accounts for signing challenge overflow. Together the extras are below $2^{-191}$ for $Q,q_S,q_K\le2^{64}$ and below $2^{-127}$ for caps of $2^{128}$. They must fit in any remaining slack. At $q_K=2^{128}$ the seed term by itself already exceeds $2^{-128}$. The additional assumptions on oracle interfaces must also hold together. In particular, the public polynomial-only interface above does not automatically simulate the raw expansion stream or expose its rejection pattern.

**Decision.** Keep the ordinary Module-SIS theorem as a conditional reduction. For the two direct comparisons, a 128-bit classical work claim still needs either a polynomial self-target bound or an ordinary forgery bound, alongside Module-LWE, digest and reduction-cost estimates. A post-quantum claim would need a separate argument.
