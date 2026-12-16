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
