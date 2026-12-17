# How close is LatticePost to ML-DSA-65?

**The comparison now covers every new valid packet in the one-key model.** Even a second signature on a message the signer already signed counts. This is the strong-unforgeability goal described in [FIPS 204 §3](https://doi.org/10.6028/NIST.FIPS.204). The proof gives a one-way bound on success probabilities. Equal practical security remains open.

Here is a way to read the result. Suppose a strategy succeeds against LatticePost half the time. If the two additional lattice terms are each at most $1/256$, and the digest and work conditions below hold, the proof gives an ordinary ML-DSA-65 forgery with probability **greater than $31/64$ (48.4375%)**. The ordinary forger receives just the public key and public oracle access. It never asks for a signature. Lean [checks the implication](../proofs/StrongSecurity.lean). The two $1/256$ limits are hypothetical and have not been established.

[Which assumptions carry over?](assumption-coverage.md) checks the ordinary byte game, both lattice games and the resources each would need. It also gives a threshold without choosing the two example limits above.

## What counts as a win?

Use one fresh key for all 33 profiles. A frame $m$ includes the fixed label, profile tag and payload. The adversary can interleave quantum queries to ideal byte streams with classical signing attempts, inspecting each result before choosing the next step. A rejection spends one attempt. Only successfully issued signatures enter the history. A fatal setup or signing error ends the experiment without a win. The adversary makes one final classical submission.

The public verifier reconstructs $w$, the 1,536 high digits of the commitment, from the signature and public key. Call $(m,w)$ a verification point. The actual challenge input consists of the message digest and $w$. This distinction matters if two frames hash to the same digest.

| Valid final submission | Strong win? | How it is covered |
| --- | --- | --- |
| A frame the signer never signed, including one that drew only rejections | Yes | New verification point |
| Already signed frame, different commitment from every reply on that frame | Yes | New verification point |
| Already signed frame and commitment, different signature from every issued one | Yes | Short relation in the public matrix |
| Exact replay of a previously issued tag and signature | No | Excluded by the game |

[Honest verification](../proofs/HonestVerification.lean) proves that a successful modeled attempt recovers its intended payload and passes the ordinary byte verifier. [StrongPackets](../proofs/StrongPackets.lean) proves that the strong verdict on an accepted submission is exactly exclusion of previously issued pairs of tag and 3,309 signature bytes. The canonical encoding and unique recovery for a given tag make this equivalent to checking the framed message and signature. Invalid encodings lose.

## The comparison

Let $P_s$ be the strong win probability, $r$ the maximum outside raw reads and $T$ the maximum attempted signatures along any execution. For $3r+1\le 2^{125}$ and $T\le 2^{104}$, [`Strong.raw`](../proofs/StrongComparison.lean) gives

$$
P_s \le O + 2D_1 + S + C_{\rm struct} + 2^{-918}
       + 4(2r)^2(2^{-256}+2^{-512}).
$$

| Term | Precisely what must be bounded |
| --- | --- |
| $O$ | [Ordinary verification](rounded-bridge.md) under the encoded 1,952-byte public key. The reader supplies the complete framed message and a separate signature to the empty-context verifier. No signing oracle or secret low digits are supplied. |
| $D_1$ | Advantage of the one-run Module-LWE test that compares the actual full column with a private lift of the rounded public column. Twice this advantage is the exact absolute gap for the two ordinary readers. |
| $S$ | Probability that the [matrix-only client](../proofs/StrongPlayer.lean) outputs a nonzero short relation accepted by the systematic Module-SIS judge. |
| $C_{\rm struct}$ | Success in finding a pair of distinct frames with the same digest in the structured-key experiment. |
| Last two terms | [Signing simulation](quantum-simulation.md) and [hidden key setup](seeded-proof.md) in the ideal model. |

Here $S$ denotes the systematic Module-SIS score alone. The [earlier work analysis](conditional-128.md) used that letter for the seed target, written $T_{\rm seed}$ below.

The rates refer to particular clients derived from the same strategy. Each runs the strategy once, with no guess of which signing attempt will matter. Their work budgets apply separately. An upper bound for a larger class of ordinary forgers also bounds $O$ if its setup, verifier, oracle access, messages and resource allowances include this reader.

**Without signing attempts** [`Strong.keyOnly`](../proofs/StrongSecurity.lean) gives $P_s\le O+4(2r)^2(2^{-256}+2^{-512})$. This case needs no decision, short-relation or digest-collision assumption. The extra terms arise when the adversary can interact with the modified signer.

## Why the two cases suffice

1. **New verification point.** The [simulator](../proofs/QuantumPartition.lean) changes the challenge table only at the full addresses of successful replies. At an untouched address the ordinary verifier sees the original answer. At a touched address a winning new point must have a different frame with the same digest and commitment. The [collision client](../proofs/QuantumCollision.lean) can report two distinct frames. Comparing only digests would discard the case of a second signature on the same frame with a new commitment.
2. **Repeated verification point.** Pick the first matching issued reply in the stored history. Both signatures verify against the same digest and commitment, so the entire 48-byte challenge seed agrees. Equal responses would force identical hints because toggling a hint always changes its recovered digit. This would be an exact replay. The response difference is therefore nonzero. [CommitmentBinding](../proofs/CommitmentBinding.lean) proves the coefficient bounds below.

Write $R_q=\mathbb Z_q[X]/(X^{256}+1)$, $q=8380417$ and take a uniform $A\in R_q^{6\times5}$. For response difference $z$ and $u=-\operatorname{center}(Az)$ the proof gives

$$
[I_6\mid A]\,(u,z)^{\mathsf T}=0,\quad z\ne 0,\quad
\lVert z\rVert_\infty\le524090,\quad \lVert u\rVert_\infty\le1047554.
$$

Both responses lie in the same interval of width at most 524,091. Each corrected digit bounds the corresponding centered residual by $2\gamma_2+1$. [StrongStandard](../proofs/StrongStandard.lean) verifies containment in the systematic Module-SIS relation with radius $\max(2(\gamma_1-\beta),4\gamma_2+2)=1048184$ from the [Dilithium round-three specification §6.1, equations (6)–(8), and §6.2.2](https://pq-crystals.org/dilithium/data/dilithium-specification-round3.pdf#page=24). The difference of 630 is a coefficient margin. It gives no estimate of bits of security.

[StrongGame](../proofs/StrongGame.lean) lifts the split through measurements, rejections, retries and fatal stops. [StrongMatrix](../proofs/StrongMatrix.lean) proves that supplying the uniform matrix at the public seed and sampling the other setup data privately gives the correct joint law, including consistent raw prefixes. The matrix client can generate its own short secrets and run the modeled signer internally. [`scoreEq`](../proofs/StrongPlayer.lean) verifies the same score in a separate game. Its sole external input is the matrix. The judge checks only the two output vectors. The private draws and gates still have to be paid for.

## Concrete work and two sufficient sets of assumptions

Use the [indexed memory prices](resource-bounds.md) and a shared reservation $W+2^{22}r+2^{26}T\le 2^{128}$, where $W$ includes all the strategy's local work. For the corresponding key distribution assume the external [ideal digest estimate](conditional-128.md) $C\le4096(2r+T+2)^3/2^{512}$. Lean bounds the combined digest, simulation and setup terms by $2^{-39}$. Each constructed client fits an arithmetic reservation of at most $B=2^{128}+2^{122}+2^{113}$ units, less than 1.0157 times the original ceiling.

[StrongComparison](../proofs/StrongComparison.lean) and [StrongSecurity](../proofs/StrongSecurity.lean) prove two independent implications. Each row suffices for $P_s<1/2$ at that workload, subject to realizations within the stated prices and the relevant digest estimate.

| Route | Upper bound on $P_s$ | Example sufficient limits through $B$ |
| --- | --- | --- |
| Ordinary verification, structured digest experiment | $O+2D_1+S+2^{-39}$ | $O,D_1\le 1/8$ and $S\le 1/16$ |
| [Direct lattice games](quantum-hardness.md), uniform digest experiment | $D_{\rm full}+T_{\rm seed}+S+2^{-39}$ | $D_{\rm full},T_{\rm seed}\le 3/16$ and $S\le 1/16$ |

The first row also gives $O\ge p-2D_1-S-2^{-39}$ for any observed or hypothesized $P_s\ge p$. The second uses a different Module-LWE test and a seed-aware SelfTargetMSIS game with radius 724,481. Its shared 48-byte seed and expansion interface must be covered explicitly. Matching a published coefficient bound does not identify this interface with a polynomial-output random oracle. Neither row assumes that an ordinary signature on an arbitrary message decodes to that message.

[StrongWork](../proofs/StrongWork.lean) reserves for the matrix client

$$
W+2^{26}+2^{24}+r(2^{22}+3976)+T(2^{26}+2^{20})+2^{27}+1024T.
$$

An 8,192-byte record can hold a tag, up to 1,440 payload bytes, 3,309 signature bytes and 768 packed commitment bytes. Even reserving a record for every attempt takes at most $2^{118}$ bits at this workload. This is only the record allocation. Actual sampling, consistent private tables, coherent memory, preparation, arithmetic and all auxiliary state need independent implementation and cost justification. The Lean path proofs check the schedule given prices. They do not synthesize a physical machine.

## What remains open

The ordinary route still needs numerical bounds for the ordinary reader and both additional lattice terms at the derived costs. The direct route needs numerical bounds for all three lattice games. The ideal-stream and fresh-mask assumptions, one-key scope and generic rejections exclude concrete SHAKE behavior, key reuse across protocols, side channels and faults. The signer changes the ML-DSA signing algorithm. The result gives neither FIPS conformance nor a production security level.

Run `sh proofs/check.sh --wire` for the formal and cross-language checks and `python3 tests/strong_comparison.py` for independent finite examples and arithmetic. The [production assessment](production.md) lists the remaining implementation work.
