# Defensive verification of the C reference

The [recovery guide](recovery.md) connects the extracted wrapper, decoder
loops, provider boundary and release check to the Lean theorems.
The [candidate guide](candidates.md) covers recovery before publication,
failed verification and paired histories over retries.
The [field writer guide](writer.md) connects the C byte equations to
packed responses and commitments, including fields that share a byte.
The [hint proof](hints.md) completes the response and hint suffix for
successful and rejected attempts in both modes.
The [polynomial proof](polynomials.md) derives the finishing inputs from
the transform loops and connects single attempts on random byte buffers
to the existing signing and recovery models.
The [key and signing proof](keys.md) connects the expanded key bytes
and installed arrays to the two-budget signing caller, provider failures,
release conditions and paired recovery histories.
The [ownership proof](lifetime.md) checks the constructor, temporary
allocations, workspace cleanup and disposal across sequential calls.
The [memory proof](memory.md) derives selected WP Typed operations from
the solver input, checks native and logical layouts, and connects memory
effects to the Lean interpreters for both builds.
The [refinement proof](refinement.md) derives every prefix of the
modeled recovery buffer operations, signing field writes and suffix
updates from individual operation contracts.
The [coverage report](coverage.md) lists both builds by function. The
[trace argument](flow.md) describes the conditional side-channel result.
The proofs concern the reference library. Production builds do not include
any verification header.

## Reproduce

From a clean checkout, use the pinned Lean version and the ordinary C
development headers for Clang. The proof run used Lean 4.22.0, Clang 19,
Debian 12 Frama-C 25.0-beta Manganese, Why3 1.5.1 with its Z3 driver,
Z3 4.8.12 and CVC4 1.8. Run `why3 config detect` on a fresh installation.
The offline runner depends on this version's export and log formats.

```sh
python3 verification/test_verification.py
python3 verification/flow.py
python3 verification/memory_layout.py
python3 tests/source_scalars.py
python3 tests/source_loops.py
python3 tests/source_recovery.py
python3 tests/source_refinement.py
python3 tests/source_candidate.py
python3 tests/source_writer.py
python3 tests/source_hints.py
python3 tests/source_poly.py
python3 tests/source_key.py
python3 tests/source_sign.py
python3 tests/source_lifetime.py
sh proofs/check.sh --wire
python3 verification/wp.py --out ../wp-results
python3 verification/coverage_report.py ../wp-results
```

The WP output directory must be new. Both public request functions use
path splitting. A change in the number of goals can reflect splitting a
single property over more paths. It retains the annotated C copies,
external headers, commands, raw WP reports, solver inputs and transcripts.
Omitting `--out` uses temporary storage. For a quick partial run use
`python3 verification/wp.py --group layout --mode 44`. The coverage report
requires all groups in both modes. It compares the memory definitions
in the exported tasks with the tracked Lean source and checks the
coverage table. Use `--write` only to record reviewed changes.

Each build uses C11, x86-64, the WP Typed memory model and the default
`-wp-rte` checks. The additional `conversions` group selects all functions
and checks the 115 generated pointer formation and 15 signed narrowing
obligations with `-warn-invalid-pointer` and `-warn-signed-downcast`.
It reports the 17 functions with such obligations. Counts are per build.

## What the tools check
The sidecars use one-based source line numbers. The overlay checks the existing
SHA-256 pins, adds specification comments and explicit external function bindings
in temporary copies, then checks that removing these insertions reproduces the
files exactly. Verification headers stand in for libc and OpenSSL. The three
typed zero-fill contracts avoid unsafe memory model casts. The complete-array
and complete-polynomial calls must each prove the exact byte count and
writable destination. The code ignores each memory routine's return value.
Never use these headers for the executable. Proofs depend on C semantics,
callee contracts, the front end, WP, Why3 and the external solvers.

Each run starts with an empty
offline proof cache. WP labels externally exported tasks as failed in this
mode. The runner reconciles every task against the report, strips the single
Why3 file header and requires Z3 or CVC4 to answer `unsat` on the unchanged SMT-LIB
body. An inconclusive solver run may retry the identical formula with another
solver or another Z3 configuration. A missing goal or unresolved result fails the run.

## Coverage

- `layout` covers tag classification, the public size table's index, upper
  bound, exact tag size and zero case, the width calculation for valid tags, and the
  conditional reads, shifts and 20-bit upper bound in `field` under its
  span and width assumptions. See the separate
  [source comparison](../docs/source-correspondence.md) and integer table checks.
- `math` checks the product, centered representative and high-part formulas
  on their stated domains. It also checks the single subtraction formula
  below three moduli and the exact residue and range of signed reduction. It checks
  the reciprocal residue bound using the separately proved widened product estimate.
- `scans` checks the sampler and challenge loops, including variants, array
  boundaries, shift counts, frame conditions and Boolean returns. The
  preconditions require valid disjoint buffers and a bounded public sampler
  divisor. The resulting offsets are bounded by 20 bits. The probability law
  is a separate question.

- `transforms` and `products` check bit-reversal, forward and inverse stage
  bounds, loop variants, the final inverse coefficient range and the two
  polynomial product wrappers. The stage predicates enumerate each permitted
  stride. WP also checks the running root and dot-product ranges, each
  pointwise product before inversion and the changed and untouched index
  ranges of the final scaling loop. The [Lean transform proof](polynomials.md)
  establishes equivalence for the interpreted array operations.
- `packing` bounds the bytes touched by each output field and checks
  their new values against the original bytes and shifted word.
  `finish` checks initial suffix zeroing, finishing-loop safety under
  the coefficient ranges in the contract and
  exactly Z response visits, W residual visits and W times OMEGA hint visits,
  including when the candidate is rejected. It checks the hint comparison,
  slot updates, weight bounds and the current row count. On success the
  final row count is at most OMEGA. A successful finish requires
  every response to lie inside its assigned interval and the mode's absolute
  bound. The last masking loop preserves every byte on success and clears
  the entire suffix on rejection. The successful mask uses the separately
  proved byte identity `255 & x = x` for unsigned bytes. The group also
  enables the existing word reduction facts, including `neg_cast` for
  the conversions of signed differences in the response guards.
- `provider` proves frame layout including the exact label, tag and message,
  XOF wrapper safety, and bounds and variants in matrix expansion. Opaque
  handles, effects on provider state and the XOF content are external.
- `encode` and `decode` check buffers, integer safety under the selected
  runtime checks, Boolean results and loop variants. Encoding uses the
  exact size for each valid tag, linked to the public size table by WP. Decoding discharges
  the conditional read contracts for the packed response.
- `recovery` proves on the public C entry point that success is equivalent to
  receiving 1 from the verifier in that call. A ghost variable starts at
  zero and records the actual reply. The proof distinguishes a failed
  decoder, setup failure, a zero verifier reply and any other error reply.
  At the calls, the public key and signature agree with the original buffers,
  the frame has the label and input tag, and the caller output is still zero.
  A ghost observer records an arbitrary in-range frame body byte immediately
  before verification. On success the corresponding output byte must match.
  The complete output equals the frame body before the workspace is cleared.
  The internal decoder preserves the preceding frame header. Its only caller
  provides that readable header in the same array.
  Every other return leaves all supplied
  output bytes zero. This relies on the provider and memory contracts and
  does not prove cryptographic validity. Buffers must be disjoint, live and
  sized as advertised. The model assumes separation from the static label.
- `keys` checks the raw key decoding bounds, transformation calls,
  error flag range and the high and low comparisons when the current
  error flag is zero. The [Lean setup model](keys.md) separately relates
  the resulting arrays to the signing trial.
  `lifetime` covers key setup and the disposal call. A returned key has the
  requested nonzero budget and its public bytes match the caller's output.
  Failed creation clears the supplied output. Ghost state records signer
  allocation and the cleanup sites for the pair, raw bytes and signer.
  The returned signer is separate from the caller output. Matrix and
  key expansion preserve the public-key bytes. The allocation declarations
  in [allocation_model.h](include/allocation_model.h) take caller references
  solely to state freshness relative to live objects. They assume usable,
  disjoint storage or null. Retirement has no modeled effect on surviving
  objects. Liveness, lack of leaks and physical erasure are separate issues.
  The public constructor has no general frame postcondition.
- `attempt` proves all call preconditions and loop obligations for a complete
  signing attempt under the stated layout and lower-endpoint ranges. Any
  nonfatal return has exactly the three visit totals above. Each iteration
  separately justifies the input bounds used by the finishing proof.
  WP propagates the interval and absolute bounds from `finish_trial` through
  `attempt` to the point immediately before the caller invokes recovery.
  This assertion also applies to candidates the provider will later reject.
  The separate [Lean proof](../proofs/CandidateRecovery.lean) connects these
  checks and the packed response to the requested bytes in the model.
- `sign` checks each path of the public retry loop. Ghost state records one
  charge next to each pair of decrements and marks entry to the release branch
  after both recovery and equality checks. Charges stay within both initial
  limits. On a non-error return the charges plus remaining key budget equal
  the initial budget. An internal error sets the budget to zero. Success
  requires a positive charge and verifier reply 1. At release the recovered
  bytes equal the requested message, the observer matches it and the entire
  copied signature equals the candidate passed through recovery.
  The proof also preserves every public-key byte through retries and
  checks that the workspace allocation and disposal sites agree on exit.
  Every non-success return leaves the writable signature range zero. As for key creation,
  there is no general frame postcondition on this public entry point.

## Assumptions

[WordFacts.lean](../proofs/WordFacts.lean) checks the mathematical statements
in [word_facts.h](include/word_facts.h) separately. WP imports the 15 facts
as ACSL axioms in the relevant groups. A regression test compares their
names with Lean theorems and axiom reports. The correspondence of the
statements, including integer remainders, bit operations and shifts, is
manual. Run the Lean build as well as WP.

The scope is the library in `reference/latticepost.c` and `reference/checks.h`
for both modes. Clients and the demo are outside the scope. Each selected
function is checked against its contract. Internal calls rely on those
contracts. An individual group does not check all its callees. The full
selection covers all 30 reachable definitions and has a variant for each
of the 45 loops. This is modular verification of specific properties. Full
functional equivalence to the Lean scheme remains open.

Assume the documented exclusive ownership, real lengths, disjoint buffer
ranges, valid objects and separation from immutable globals. In particular
the separation clauses apply as written even for null pointers paired with
nonzero lengths. Refer to the retained WP memory model hypotheses. Arithmetic
uses the selected machine model. The default runtime checks do not prove every
possible C property, such as initialization, absence of unsigned wrap, object
lifetime or constant instruction latency. The provider contracts do not cover
randomness quality, hash or signature algorithms, handle state, internal
memory effects or side channels. No deployment or hardness claim follows.
