# Reproducing the proof-cost experiments

The target H is [`LatticePost.Fixed.Hard`](../../proofs/Hardness/Claim.lean).
It is an open proposition. We ask how cheaply a program could **produce a
certificate** for H under one chosen machine and decoder. We also measure
a separate proxy for **checking** declarations. Neither exercise estimates
the cost of forging a signature.

## Reproduce

From the repository root run

```sh
sh proofs/check.sh --audit
```

Use the official Linux Lean 4.22.0 distribution at commit
`ba2cbbf09d4978f416e0ebd1fceeebc2c4138c05`, matching `leanc` on PATH,
Python 3.11+ with assertions enabled, a POSIX shell and a C++17 compiler
with POSIX threads. The search uses eight threads and takes several minutes
including the clean Lean build. The script regenerates all outputs under a
temporary directory, reports the counts and cleans up on exit. The normal
Lean build skips the search. Add `--wire` for the separate wire fixtures.

Both kernel drivers import only `Hardness.Claim` and its dependencies at
trust level zero. The drivers' own imports and later proofs are unavailable
as premises. The dictionary has 86,851 names in this build. The results
depend on that environment, the decoder, and the exact theorem input.
Changing an import can change the experiment even if the input is unchanged.

## Generation audit results

| Stage | Observed count |
| --- | ---: |
| Complete compact encodings through four bytes | 1,726,043 |
| Nonempty balanced programs of at most twelve commands | 9,358,238,470 |
| Programs requiring execution after the static filters | 2,893,955,739 |
| Distinct outputs longer than four bytes within budget | 442,569 |
| Complete longer expressions, maximum length 11 bytes | 12,575 |
| Candidates accepted for H | 0 |

The observed exclusions support a lower bound of **46** on the score of
any successful program for this machine. The Lean theorem
[`ProofInfo.VM.cutoff`](../../proofs/Hardness/Tape.lean) is conditional on
the two finite exclusions below. We do not know whether any program succeeds,
let alone whether one scores 46. A score of 46 does not imply a runtime of
$2^{46}$ ticks, a 46-bit proof or 46 bits of security.

## Target and price

The exact input is target.txt, consisting of 210 UTF-8 bytes with LF endings,
taken from [Claim.lean](../../proofs/Hardness/Claim.lean). Its SHA-256 digest is
`405bedb5ca1d91ccabdc9a3808bbbefce0376194a881208740707ac64d5b31ef`.
The target type is the constant H without arguments. It asserts the strict
half-success bound on the concrete coordinate game with ideal streams,
common caps and a work budget of 2^128. The relation to the intended physical
machine and the additional distributional obligations are discussed in
[the findings](../../docs/hardness-findings.md). Neither the truth of H nor a solution to the original
cryptographic question is assumed.

A generator of L bits halting after T ticks costs L + ceil(log2 T). For an
empty execution charge one tick. The information cost is the least such
price over all generators producing accepted certificates, or infinity if
none does. The theorem statement is free conditional input. Every certificate
byte costs at least eight ticks. Verification time is excluded.

This adapts [Jan Krajíček, Definition 3.1](https://arxiv.org/pdf/2104.04711#page=8)
to a fixed Lean certificate relation. It does not use the polynomial
verification premise of the original propositional proof-search analysis.

## Machine

* A leading zero followed by m whole bytes emits exactly those bytes in
  max(1,8m) ticks. Total program size is 1 + 8m.
* A leading one followed by n groups of three bits selects a two-way
  unbounded tape initialized to zeros. Total program size is 1 + 3n.
  Groups in ascending order 000 through 111 mean the eight commands
  `> < + - , . [ ]`. All encodings use most significant bit first.
  Moves change the head by one. Arithmetic wraps on unsigned bytes.
  A comma reads the next byte of target.txt and writes zero after EOF.
  A dot prints the current byte in eight ticks. All other commands use
  one tick each. On zero, [ jumps immediately past its matching ]. On
  nonzero, ] jumps immediately past its matching [. Fallthrough advances
  by one command. Falling off the end halts.
* Reject unbalanced brackets, incomplete code groups and nonhalting runs.
  Exceeding the current time cap excludes only a run at that price.

[Tape.lean](../../proofs/Hardness/Tape.lean) defines this machine and proves the output rate and cutoff. The
definition of Plays asks for exactly the reported elapsed time. Loop fuel
allows the final check for halting after the last paid instruction.

## Certificate decoding

A compact certificate is one closed prefix-encoded Lean Expr with no trailing
bytes. The driver submits it as the body of a safe monomorphic theorem called
InfoCandidate with type H. All names in the frozen kernel environment are
sorted by Lean Name.lt. Each reference supplies level zero for every universe
parameter. The following tags are decimal.

| Tags | Meaning |
| --- | --- |
| 0 | Application, then function and argument |
| 1, 2 | Lambda or dependent function type, then domain and body |
| 3 | Let binding, then type, value and body |
| 4–7 | Bound variable 0–3, counted outward from the innermost binder |
| 8–15 | True, True.intro, False, False.elim, And.intro, Eq.refl, id, H |
| 16–143 | One following byte b, rank (tag−16) × 256 + b |
| 144 | Two following bytes as a big-endian integer plus 32,768, giving the rank |
| 145 | Top-level general certificate branch described below |

Binders are anonymous and explicit. A let uses mkLet with its default
nondependency flag. Ranks start at zero. Out-of-range references, unknown
tags, free variables, incomplete expressions and trailing bytes are rejected.

Tag 145 reserves a general branch of at least five bytes overall. It can
stand for a longer proof format such as a complete Lean module over Claim
with all helpers supplied. The exclusion is independent of that decoder.
No output of five or more bytes within budget begins with that tag.
The audit would stop on such a record. It never evaluates generated source code.
We permit only the axioms `propext`, `Classical.choice` and `Quot.sound`
in accepted proofs. Even kernel acceptance via a disallowed axiom would
stop the exclusion audit for investigation.

## Coverage argument

1. Any accepted output of at most four bytes would have to be a closed
   expression. With a binary root there must be exactly two atomic children,
   at most one of which can occupy two bytes. The let case needs three
   single-byte children. Only an in-scope body can use the nearest variable.
   A single atom may instead use the entire dictionary. AuditKt.lean checks
   all 1,726,043 encodings in these cases.
2. All longer outputs need T ≥ 40. A five-byte literal already scores 47.
   In the tape branch, 1 + 3n + 6 ≤ 45 gives n ≤ 12. Test at time limit
   2^(45−1−3n). A non-looping output instruction runs at most once. If there
   are fewer than five static dots, a dot must appear inside a loop and at
   least one +, - or comma is necessary to enter a loop from zero cells.
   The empty program emits nothing. Empty loops and loops containing just
   one dot cannot terminate once entered on a nonzero cell.
3. tape.cpp enumerates balanced code strings passing that necessary test.
   coverage.py independently counts strings of each length via the unique
   first-symbol decomposition of the balanced grammar. The counts agree.
   This checks the counts. A proof of enumerator completeness remains open.
4. Each row of the temporary `all.txt` is the hexadecimal output, a score and a witness
   program. Equal outputs retain the least pair in score and ASCII program
   order. verify.py independently simulates each witness, checks the target
   bytes and classifies the outputs using an iterative parser. The Lean
   parser separately processes all long outputs. parsed.txt contains the
   12,575 complete longer expressions with witnesses. Replay.lean reruns
   their generators in the Lean VM at the recorded times. The kernel driver
   rejects every one of them. Unsafe and partial references are ineligible. An inconclusive kernel
   result on an otherwise eligible term invalidates the run.
5. The controls include a proof of True, the identity proof of H → H, and a
   five-byte application proving True. Their acceptance tests positive paths
   through the decoder and declaration checker. None is a proof of H.

## Evidence and limitations

[Information.lean](../../proofs/Hardness/Information.lean) proves the search equivalence, time tradeoff, simulation
transfer, output cost and explicit-list bound. Tape.lean proves the reduction
to finite tests. The finite test premises
are supported by executable evidence. Kernel implementation correctness,
enumerator completeness and the connection from the logs to the hypotheses
are not certified inside Lean. This is a lower bound for the specified U and
decoder only. For another generator with the same decoding and serial output
rate, the exclusion through four bytes alone gives a lower bound of six.
Using different instructions or allowing free preprocessing requires a new
comparison.

## Separate declaration audit

[Audit.lean](Audit.lean) measures a proxy $C = S + D$ for bundles of safe
definitions and theorems, including helper declarations and generated
equations. The final theorem has the literal type H. Each declaration costs
one header unit plus its universe parameter count and the expression-tree
sizes of its type and body. See `units` for the exact constructor and literal
prices. Shared subterms are charged at each occurrence. $D$ sums Lean's
diagnostic unfold counts with counters reset at every declaration. This
proxy omits many costs of elaboration, checking and proof discovery.

For $C < 5$ there is no room for a helper, application, binder, let or
projection. Sorts and literals have the wrong type. Ignoring metadata leaves
a monomorphic constant or a one-universe constant instantiated at zero.
Of 60,315 such trials, 59,674 had type mismatches and 641 were unsafe or
partial. This small exclusion combines a syntactic argument with a kernel
scan. It applies only to the specified format.

| Replay | Observed proxy units |
| --- | ---: |
| [Control.lean](../../proofs/Hardness/Control.lean), empty program | 47,739 |
| [Compact.lean](../../proofs/Hardness/Compact.lean), boundary equivalence | 395,816 |

Given a named proof of `Edge` after the second extension, a declaration
applying `finish` costs five more units. Given a named proof of `False` in
the base environment, elimination would cost eight more. The driver tests
these implications using bound variables. It supplies neither premise.
[Budget.lean](../../proofs/Hardness/Budget.lean) formalizes how price bounds
transfer **if** such transformations are available at the stated cost.
