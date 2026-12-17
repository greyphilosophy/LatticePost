# How much do the omitted low bits matter?

**The ordinary forgery game can use the rounded public key alone.** With adaptive signing attempts, the reduction pays for this change with a Module-LWE comparison. Lean proves the exact difference in success rates for a given reader and its randomized public-key version. A bound on the size of that difference is still a computational assumption.

This refines the [structured-key work theorem](conditional-128.md). It also identifies the same ordinary byte verifier in the [earlier quantum comparison](quantum-forgery.md). The proof covers one key and new verification points across 33 profiles, with quantum queries to ideal streams and classical signing requests, retries and submissions.

## The two readers

Write $t=As_1+s_2=8192t_1+t_0$ and let $p=t_1$. Fix an ordinary reader. Both versions submit to the same verification equation using $p$. Neither version asks an ordinary signing service for signatures.

| Score | Input and private simulation |
| --- | --- |
| $F$ | The reader receives the genuine $t$ as extra information. |
| $O$ | Given $p$, the reader draws one compatible column $t'$ and uses it throughout the run, including state preparation and all retries. |

For each coordinate of $p$, draw a uniform residue in its rounding cell. The cells at 0 and 1023 have sizes 4,097 and 4,096. Interior cells have size 8,192. Independent draws modulo 33,562,624 suffice because all three sizes divide it. The [rounding proof](../proofs/RoundLift.lean) shows that compressing and resampling a **uniform** column preserves its distribution. It makes no such claim about structured keys.

For a general reader these scores refer to the mathematical verification game. For a compiled LatticePost strategy, $O$ also equals success at the byte interface below. The comparison pairs each reader with its own public-key version. It does not identify the gap between the best possible readers in two different games.

## One run gives an exact identity

Given a Module-LWE challenge $(A,t)$, select one branch with a fair coin.

1. Use the given $t$. Accept on ordinary verification success.
2. Use a fresh compatible column for $p$. Accept on ordinary verification failure, including aborts.

Each invocation runs the reader once. The verifier uses the original read-only challenge oracle. Both branches sample the same distribution of independent background data. Average over that data **before** taking the absolute difference of acceptance probabilities.

With a uniform column, [the test](../proofs/RoundedReader.lean) accepts with probability $1/2$. With a structured column it accepts with probability $(1+F-O)/2$. If $D_1$ denotes the absolute difference of these two probabilities, [exactGap](../proofs/RoundedGap.lean) gives

$$
|F-O|=2D_1,\qquad F\le O+2D_1.
$$

Only the ordinary verdict enters this test. The structured digest collision event stays separate. This detail distinguishes $D_1$ from the earlier comparison's decision term. Neither the identity nor the use of uniform rounding gives a numerical upper bound on $D_1$.

## The ordinary verifier gets a separate message

[The seeded experiment](../proofs/RoundedSeed.lean) parses the 1,952-byte public key into the matrix seed and $p$, and obtains $A$ through public expansion. The reader supplies independent private reference tables for the hidden setup roles. It receives no genuine low digits, short vectors or signing interface. The machine model must pay for access to these tables.

For a canonical frame, [the output conversion](../proofs/OrdinaryBytes.lean) supplies the complete message (36-byte label including NUL, profile byte, then payload) and a separate 3,309-byte signature. The verifier parses the signature, hashes the public key and message with the empty-context prefix, and checks the ordinary equation with the original challenge. Only the reader handles recovery and interval filtering. The byte lengths and pure verification format follow [FIPS 204, Table 2 and Algorithms 3 and 8](https://doi.org/10.6028/NIST.FIPS.204).

[`sameRun` and `ordinaryEq`](../proofs/RoundedWire.lean) preserve the score through reads, measurements, attempts and retries for the compiled strategy. [`sameEndpoint`](../proofs/RoundedEndpoint.lean) identifies $O$ with the earlier ideal stream reader. A security bound for ordinary chosen-message forgery could cover this no-signing reader if its setup, oracle access, resources and message space match. These identities alone give no concrete bound for SHAKE or for a physical signer.

## Two sufficient conditions for the work goal

Let $P$ be the probability of a forgery at a new pair of frame and reconstructed commitment. The [strong comparison](strong-comparison.md) adds the separate case of a new signature at a repeated pair. With $r$ outside reads and $T$ attempts satisfying $3r+1\le2^{125}$ and $T\le2^{104}$, [`raw`](../proofs/Rounded128.lean) gives

$$
P\le O+2D_1+C_{\rm structured}+2^{-918}+4(2r)^2(2^{-256}+2^{-512}).
$$

Use the [work reservation and external digest estimate](conditional-128.md#work-and-memory). Under $W+2^{22}r+2^{26}T\le2^{128}$, the collision and simulation costs together are at most $2^{-39}$. Put $B=2^{128}+2^{122}+2^{113}$. Either row suffices for $P<1/2$, conditional on the implementation costs and the bounds in that row.

| Comparison | Ordinary success through $B$ | Module-LWE advantage | Bound on $P$ before adding $2^{-39}$ |
| --- | ---: | ---: | ---: |
| [One run](../proofs/Rounded128.lean) | $O\le1/16$ | $D_1\le3/16$ through $B$ | $7/16$ |
| [Four runs](../proofs/RoundedTradeoff.lean) | $O\le1/64$ | $D_4\le9/32$ through $4B$ | $111/256$ |

These are alternative sufficient thresholds. The four-run comparison allows a larger advantage for a different, more expensive test and requires a smaller ordinary forgery probability. The required hardness bounds remain open.

### Why four runs work

Fix $A$, the base challenge table, the auxiliary data and $p$. Write $x(t)$ for success conditional on the supplied column, and $y(p)$ for its mean over compatible columns. Run the given-column reader once and the public-key version three times. Start each run independently with fresh private randomness while sharing the fixed inputs. Accept when the first run succeeds and all three public-key runs fail. This needs reproducible initial states. It never copies an intermediate quantum state.

The conditional acceptance probability is $x(t)(1-y)^3$. In the uniform experiment the conditional mean of $x$ is $y$. Its contribution is at most $27/256$ because

$$
27-256y(1-y)^3=(4y-1)^2\big((4y-5)^2+2\big).
$$

The maximum occurs at $y=1/4$. On structured inputs $x\le x(1-y)^3+3y$. Averaging and writing $D_4$ for the absolute difference in test acceptance gives [the alternative bound](../proofs/RoundedFilter.lean)

$$
F\le 3O+D_4+27/256.
$$

[The moment proof](../proofs/RoundedMoments.lean) conditions on the shared table first. Multiplying globally averaged probabilities would miss correlations through that table.

### What the costs cover

[The schedule](../proofs/RoundedWork.lean) adds $2^{24}$ units to the full-column reader's reservation per run. This fits under $B$ and allows an illustrative 256 units per coordinate, 262,144 per matrix polynomial and $2^{22}$ for packing and control. The four-run decision test reserves up to $4B$. The ordinary reader still runs once. These prices assume the indexed memory model and charged oracle access. Lean verifies the arithmetic and the client path bounds. Implementing all initializations, table accesses, sampling and verification at these prices is a separate obligation.

The theorems use exact uniform coins. For an optional bounded implementation, discard the incomplete final block of a uniform 128-bit word before reducing modulo 33,562,624. With two independent words per coordinate the union bound on exhaustion in one lift is below $2^{-195}$ by `coinArithmetic`. Budget any such approximation separately for each lift.

## Two different limits

- **No signing attempts.** [`noSigns`](../proofs/Rounded128.lean) gives $F=O$ for the compiled reader. [`withoutAttempts`](../proofs/RoundedEndpoint.lean) gives $P\le O+4(2r)^2(2^{-256}+2^{-512})$ directly. Only the hidden setup comparison remains. This needs neither a Module-LWE bound nor a digest collision estimate.
- **Success at most $2^{-128}$.** At $r\le2^{59}$ and $T\le2^{104}$, [`probability128`](../proofs/RoundedEndpoint.lean) needs the structured digest estimate and $O+2D_1\le31\cdot2^{-133}$ at the actual client costs. The work theorem's constant probabilities do not imply this stronger premise.

## Reproduction

Run `sh proofs/check.sh --wire` for a clean Lean build and the executable comparisons. The [wire tests](../tests/wire_interface.py) require an OpenSSL CLI with ML-DSA-65 support. They verify four deterministic public fixtures using separately constructed messages and reject changes to the framing, tag, payload, signature or key. Run `python3 tests/rounded_bridge.py` for [independent rational checks](../tests/rounded_bridge.py) of unequal cells, both signs of the gap, shared-table dependence and both budgets.
