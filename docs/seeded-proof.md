# Quantum forgery with ideal seeded key generation

**A 32-byte secret seed now starts the Lean game.** The earlier [expanded-key proof](quantum-forgery.md) starts with an independently sampled matrix and short coefficients. This proof derives the key from ideal functions and lets the strategy query those same functions throughout the game.

[SeedComparison.lean](../proofs/SeedComparison.lean) proves the following one-key bound for all 33 profiles at a new pair of frame and reconstructed commitment. The [strong comparison](strong-comparison.md) also covers new signatures at repeated pairs. Signing requests and submissions are classical. Outside queries can be coherent.

$$
P_{\rm seeded}\le P_{\rm ordinary}+2D+C+2^{-918}
          +4k^2(2^{-256}+2^{-512}).
$$

* $P_{\rm ordinary}$ is the success of a constructed reader with the ordinary seeded public key, the public matrix function and **zero signing calls**.
* $D$ is the advantage of one decision test on structured versus uniform Module-LWE inputs. It samples the public label and background functions before taking the decision gap.
* $C$ counts a collision on distinct frames. The sharper theorem `comparison` charges only winning collisions. The theorem `seededReduction` bounds this by the success of an explicit client whose judge only sees the pair of frames.
* $2^{-918}$ bounds the change from [replacing the signing interface](quantum-simulation.md). The last term bounds the change from removing two hidden setup entries. All three computational terms still need independent upper bounds.

## What the counters include

Every path has at most $2^{104}$ signing trials and $2^{125}$ **combined** external challenge and setup reads, including the final challenge verification. The extra cap $k$ counts the setup reads among them. Each setup read selects one role and can superpose addresses within that role. A strategy can act on the entire answer at one address. It may change the next role, address rule, profile or message after a measurement or a classical reply. Generic failure is visible. The public matrix function is available as public background data. The theorem does not price that access.

[SeedBudget.lean](../proofs/SeedBudget.lean) checks the following allowances by clearing a denominator of $2^{918}$. These numbers only cover the last two terms.

| Cap on setup reads | Signing plus setup error |
| --- | --- |
| 0 | $2^{-918}$ |
| $2^{60}$ | At most $2^{-133}$ |
| $2^{125}$ | At most $1/8$ |

At $k=2^{64}$ the setup expression alone is slightly larger than $2^{-126}$. A claim at the $2^{-128}$ probability scale would need to account for that. A loose upper bound gives no evidence of a successful forgery.

## Keys and oracle access

The roles follow [FIPS 204, Algorithm 6](https://doi.org/10.6028/NIST.FIPS.204). For the fixed ML-DSA-65 parameters, the root role represents the inputs with suffix `06 05`. The suffix is implicit in the function's domain. Each role uses a separate ideal table. All entries are sampled once and reused.

| Function | Address | Returned value |
| --- | --- | --- |
| Root | Secret $\xi$ of 32 bytes | 128 bytes, parsed as public $\rho$ (32), private $\rho'$ (64) and $K$ (32) |
| Matrix | $\rho$ | 7,680 independent uniform field elements in the expanded model's NTT layout |
| Short vectors | $\rho'$ | 2,816 independent digits in $\{0,\ldots,8\}$ for the eleven polynomials |
| Challenge | Digest and rounded commitment | 48-byte challenge seed |

The public key is $(\rho,p)$ where $p$ is the rounded column computed from the matrix and small secrets. The strategy and starting state depend only on the public inputs. The digest depends on the label, rounded digits and frame. The signer works from precomputed key data and fresh independent masks. It never rereads a private setup address or uses $K$ for mask generation. A deterministic or hedged mask derivation using $K$ requires a separate analysis.

[SeedBytes.lean](../proofs/SeedBytes.lean) proves that parsing the raw root table has the same distribution as sampling the three fields independently, including repeated reads. [SeedSetup.lean](../proofs/SeedSetup.lean) then swaps one table entry with an independent draw at each of the three setup addresses. Each swap is its own inverse. The resulting equality holds for any judge that sees the tables, including their unqueried cells.

## Why the order matters

In the coupled game, replace the public matrix at $\rho$, the root at $\xi$ and the short vectors at $\rho'$ with the independent draws.

1. Remove the root replacement while keeping the short-vector replacement. Condition on all common data except $\xi$. Exactly one root address among $2^{256}$ can differ.
2. After the first change the private seed $\rho'$ no longer occurs in a planted root reply. Remove the short-vector replacement, treating all eleven polynomials as one block among $2^{512}$ possible addresses.
3. Keep the public matrix replacement throughout the reference game. At an ordinary seeded public key the reader uses the public matrix function and fresh independent background tables for the private roles. [The ordinary score equality](../proofs/SeedComparison.lean) proves this has the same law as averaging the expanded reader over the coupled contexts.

Attempting the second comparison first would leave $\rho'$ in the programmed root reply. Conditioning on that reply and then assuming a fresh independent $\rho'$ would be invalid.

## Why the quantum error is quadratic

Fix one change, a reference branch state $u$ and alternative states $v_x$ indexed by the changed address $x$. These states retain their branch amplitudes. Set $E=\|u\|^2$, $D_j=\sum_x\|u-v_x\|^2$ and $M_j=\|\sum_x(u-v_x)\|^2$ after $j$ setup reads. Here $D_j$ is a local distance, distinct from the decision advantage $D$ above.

[SeedMoment.lean](../proofs/SeedMoment.lean) uses the following upper bound on the remaining sum of reference minus changed failure probabilities.

$$
B_j=\frac{M_j}{2j^2}+(k-j)\frac{D_j}{j}
    +\bigl(2k^2+2(k-j)^2\bigr)E.
$$

At $j=0$ both distances vanish and the two quotients are defined as zero. A common gate preserves the bound. It adds exactly over all measurement outcomes. A classical trial uses the same signing action and coins on both sides, so averaging the next branches preserves the inequality. No measurement history is renormalized or discarded.

[SeedLookup.lean](../proofs/SeedLookup.lean) proves two inequalities using the disjoint address blocks. With the zero convention above,

$$
\frac{D_{j+1}}{j+1}\le\frac{D_j}{j}+4E,\qquad
\frac{M_{j+1}}{2(j+1)^2}\le\frac{M_j}{2j^2}+\frac{D_j}{j}+2E.
$$

Together they imply $B_{j+1}\le B_j$. At termination the outcome is fixed by the common transcript and challenge table. [SeedAdaptive.lean](../proofs/SeedAdaptive.lean) proves the bound by induction on the tree. Initially $B_0=4k^2$ for a normalized state. Dividing by the address population bounds the increase in success, since the initial branch masses coincide. The argument needs neither a fixed read schedule nor access to the contents of a superposition.

## From individual prefixes to shared queries

[SeedWords.lean](../proofs/SeedWords.lean) separately proves a conditional sampling identity for **one polynomial**. Exchange the first accepted digits with independent target digits in order. The swap preserves the rejection pattern, ignored matrix high bits and untouched suffix. Applying it twice restores both lists. If the prefix is long enough, the recovered digits are exactly the first 256 accepted values. Otherwise independent digits fill missing positions in the ideal continuation. This convention does not model a finite implementation's error return.

[SeedChecks.lean](../proofs/SeedChecks.lean) specializes the identity to 341 matrix words of 24 bits and 1,000 short-vector nibbles. Matrix sampling uses the low 23 bits and the cutoff 8,380,417. An accepted nibble $x$ becomes witness digit $8-x$, which represents signed coefficient $4-x$. The same module checks a strategy whose rejected first attempt leads to a coherent short-vector query followed by a measurement and a retry. [Independent tests](../tests/seeded_setup.py) exhaust a two-address setup game and compare all entries of its joint distribution.

The theorem `byteBound` uses the byte-valued root and ideal matrix and short-vector tables. The [shared stream extension](stream-interface.md) now composes all polynomial prefixes and permits superpositions of roles, indices and output lengths. It charges two setup probes and one challenge read per mixed call, proves a comparison for fatal errors that end the game, and bounds adaptive challenge exhaustion. The [wire proof](wire-proof.md) now supplies raw input classification, canonical packet encoding and signature-only recovery. Concrete SHAKE, implementation behavior and physical side channels remain separate. The proof does not establish a security level or [production readiness](production.md).
