# What computational hardness would suffice?

Suppose a quantum adversary forges a LatticePost packet at a new verification point with probability at least **one half** in the ideal model. If the digest collision probability is at most $1/32$, at least one of the following holds.

- A specific Module-LWE decision test has advantage at least **$7/32$**.
- A specific client produces a valid short lattice answer tied to its own hash input with probability at least **$7/32$**.

[Lean checks this implication](../proofs/WireTargetBudget.lean) for one key, all 33 profiles, up to $2^{123}$ outside raw reads and $2^{104}$ classical signing attempts per path. It does **not** establish the computation required by either task. All profiles remain [experimental](production.md).

The [resource schedules](resource-bounds.md) give per-client work and storage budgets at explicit prices. The [coefficient-query bounds](input-queries.md) establish a minimum input cost for each task. They still permit a solver to load the entire column at modest cost.

The [conditional 128-bit theorem](conditional-128.md) now applies those prices to the two clients and proves a second comparison that stays on structured keys. The second comparison assumes ordinary verification security with the actual unrounded column supplied.

## What changed in the reduction?

The [ordinary comparison](wire-proof.md#what-the-quantum-theorem-covers) asks for an ordinary key-only forgery bound and the gap of a paired decision test. The new route uses a **seed-based SelfTargetMSIS problem** and a different decision test. It needs no independent ordinary forgery premise. The two results are alternatives. Comparing the coefficients of the two decision terms alone would ignore the change of test.

Let $r$ count outside calls to the raw stream interface, including superpositions of different roles and prefix lengths. With $3r+1\le 2^{125}$ and $T\le 2^{104}$ attempts, [QuantumTarget.raw](../proofs/WireTarget.lean) proves

$$
P_{\rm wire}\le P_{\rm target}+D_{\rm full}+C+
2^{-918}+4(2r)^2(2^{-256}+2^{-512}).
$$

The [wire game](../proofs/WireGame.lean) records pairs of frame and reconstructed commitment only on successful signing. A rejection consumes one attempt. Fatal setup or signing errors stop the experiment without a win. The client may make later choices based on classical outcomes. The [packet theorem](../proofs/WirePacket.lean) covers submissions consisting only of a profile tag and signature bytes. The bound concerns a new pair under one key. A second signature at an already issued pair adds a Module-SIS term in the [strong comparison](strong-comparison.md). Side channels remain outside both models.

1. Apply the existing setup and signing comparisons. They account for the last two terms. Each raw read costs two setup probes and one challenge read. The final check has its own read.
2. On input $(A,t)$, the decision test runs the full-column simulator and scores the forgery. For a structured input, $A$ is uniform and $t=As_1+s_2$ with independent uniform coefficients in $[-4,4]$ for both short vectors. For a uniform input, $t$ is independent and uniform. $D_{\rm full}$ is the absolute difference of the two acceptance probabilities. The test samples all independent backgrounds **before** taking that difference.
3. On a uniform input, split wins by the full challenge input. A match on both digest and commitment for a winning new pair supplies two distinct frames with that digest. $C$ bounds this branch by the success of the existing [collision client](../proofs/QuantumCollision.lean). On the remaining branch, none of the private overrides affects the final input. The verifier therefore uses the original challenge reply.
4. Replace the measured submission on that branch by the lattice answer below. Negating the uniform last column preserves its distribution. [QuantumTargetReader](../proofs/QuantumTargetReader.lean) proves exact score equality for this branch, including coherent reads, intermediate measurements, rejection and retry. The client runs once with private trial coins and zero external signing calls. It needs no rewind.

## Exactly which lattice problem?

Work in $R_q=\mathbb Z_q[X]/(X^{256}+1)$ with $q=8380417$. The input consists of a uniform $6\times5$ matrix $A$ and an independent uniform column $b$ of six polynomials. The simulator uses $t=-b$. The target judge sees neither the signing history nor a signature verifier.

Write $H$ for the original 48-byte challenge oracle, $F$ for the shared expansion from a seed to a challenge, $\mu$ for a 64-byte digest and $w$ for 1,536 digits in $[0,15]$. A submission includes $(\mu,w)$, a seed $v$, a vector $(u,z,c)$ and a set of marked coordinates. The [judge](../proofs/QuantumTarget.lean) requires

$$
v=H(\mu,w),\qquad c=F(v),\qquad
u+Az+bc=523776w \pmod q .
$$

[The syndrome identity](../proofs/PolynomialTarget.lean) and injectivity of the digit encoding tie the query to the vector's actual syndrome. The witness must also meet these restrictions.

| Part | Required condition |
| --- | --- |
| $z$ | All 1,280 coefficients have absolute value at most 524,091. |
| $u$ | All 1,536 coefficients have absolute value at most 724,481. At most 55 positions may be marked. Every unmarked coefficient has absolute value at most 462,592. |
| $c$ | The expansion must match the original seed reply. The underlying short-vector predicate also checks the challenge polynomial. |

The **462,592** comes from the ordinary rounding error $261888$ plus $49\cdot4096$ for the multiplication by the low column. The larger error allowance $523777+49\cdot4096$ is needed only where a hint can change the high digit. The proof covers the modular wrap and both endpoints. Thus at least 1,481 coordinates satisfy the smaller bound. These are constraints on the answer. No number of security bits follows from the smaller interval alone.

Every accepted answer is also a [seed-based target](../proofs/Target.lean) after dropping the seed and marks. So an upper bound for that more permissive game with the **same oracle access and costs** suffices. Replacing $F(H(\cdot))$ with an independent oracle returning only a polynomial changes what the client can see. The [classical bridge](security-budget.md#a-direct-alternative-with-visible-seeds) does not establish that substitution for quantum queries.

## Two conditional budgets

[WireTargetBudget](../proofs/WireTargetBudget.lean) proves both rows. Each uses at most $2^{104}$ attempts.

| Outside calls | Setup and signing loss | Additional premises | Consequence |
| ---: | ---: | --- | --- |
| $\le 2^{59}$ | $\le 2^{-133}$ | $P_{\rm target}\le 2^{-129}$, $D_{\rm full}\le 2^{-130}$, $C\le 2^{-131}$ | $P_{\rm wire}\le 2^{-128}$ |
| $\le 2^{123}$ | $\le 1/32$ | $C\le 1/32$, $P_{\rm wire}\ge 1/2$ | $P_{\rm target}\ge 7/32$ or $D_{\rm full}\ge 7/32$ |

In the first row the four allowances sum to $29/32$ of the goal. In the second, subtracting both $1/32$ charges leaves $7/16$ for two terms. The first row bounds a **probability**. Neither row states a minimum running time.

**Digest estimate outside Lean.** For a circuit with a separate independent uniform 512-bit digest prefix, the [parallel collision bound of Chung et al., Theorem 5.29](https://arxiv.org/pdf/2010.11658#page=21) gives the conservative estimate $C\le4096(s+1)^3/2^{512}$ for $s$ sequential digest queries, using a dummy second lane. See the [derivation](quantum-comparison.md#4-from-simulated-signatures-to-an-ordinary-forgery). Sample the key hash and other stream data independently. Charge one digest per attempt, including failures. Retain successful inputs. A final submission costs one digest and earlier digests can be compared locally. A mixed read can compute and uncompute the selected digest prefix in two queries because the response preserves its address. This gives $s\le 2r+T+1$ for that realization. Lean checks the arithmetic yielding $C<2^{-185}$ and $C<2^{-125}$ respectively **given** this accounting and the external estimate. Compiling the client into that circuit model, the collision theorem and the ideal-digest premise are external. The formal comparison allows arbitrary independent auxiliary settings, even a fixed digest function, so it retains $C$ explicitly.

## Why query counting cannot settle the question

Fix any $A$. Let $S_A$ contain every rounded column obtainable from the short vectors. A genuine rounded key lies in $S_A$ with probability one. Each coefficient of a rounded column has at most 8,192 possible unrounded values, including the two shorter end cells. There are at most $9^{2816}$ short pairs. For an independent uniform full column $U$,

$$
\Pr[\operatorname{round}(U)\in S_A]
\le \frac{9^{2816}\,8192^{1536}}{8380417^{1536}} < 2^{-6431}.
$$

[PublicSupport.separation](../proofs/PublicSupport.lean) proves this for every matrix, allowing several short pairs to give the same key. Thus the statistical distance exceeds $1-2^{-6431}$ even after rounding. An unbounded membership test needs no hash queries. This says nothing about the efficiency of membership testing or the actual advantage of the decision test above. It explains why a theorem covering **all** decisions limited only by oracle calls cannot supply the desired Module-LWE bound.

[FIPS 204 §3.2](https://doi.org/10.6028/NIST.FIPS.204) identifies MLWE and SelfTargetMSIS as foundations of ML-DSA. The [quantum hardness theorem of Jackson, Miller and Wang](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=956883#page=8) requires a parameter inequality that [fails here](../proofs/DirectBudget.lean). Even with auxiliary noise one the condition $2\gamma\cdot256\cdot12 < \lfloor8380417/32\rfloor = 261888$ permits an integer radius of at most 42. Our target uses a bound of 724,481. The published theorem also assumes a polynomial-output oracle. The additional coordinate restrictions above do not establish either prerequisite.

A concrete work claim still needs a justified implementation of the priced operations and hardness evidence at those costs for the exact games. Concrete SHAKE, randomness and compiled signing behavior require [separate justification](production.md).

## Reproduction

Run `sh proofs/check.sh --wire` and `python3 tests/quantum_target.py`. The [Lean checks](../proofs/QuantumTargetChecks.lean) include a measured strategy with interference and retry, wrong seeds, too many marks, unmarked outliers and wraparound boundaries. The [independent arithmetic checks](../tests/quantum_target.py) exercise every residue, a small unequal-cell example, a four-address quantum game and both budgets.
