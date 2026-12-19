# What the source trace proof covers

The target is conditional trace equality. Compare two defined executions with
the same public inputs, allocation layout, environment outcomes and explicitly
released decisions. The abstract machine must visit the same control locations
and expose the same modeled operands for every finite prefix, even when its
private operands differ. This is a safety property. It supplies no probability
bound for a release and no claim of equal wall-clock time.

## From C to the certificates

Run `python3 verification/flow.py` with Clang and OpenSSL development headers,
then `sh proofs/check.sh` with Lean 4.22.0. The first command regenerates in
memory and compares against [FlowSites.lean](../proofs/FlowSites.lean).
Use `--write` only for a reviewed change. Both builds must produce identical
dependency rules after normalizing the public API names. The constants and
number of dynamic iterations can differ between modes. No comparison of
44-mode traces against 65-mode traces is intended.

The extractor parses both pinned translation units with the ordinary headers.
Starting at all five public functions it follows direct calls. Per build the
30 functions have 123 calls, 45 loops, 33 if statements, 35 short-circuit
operators, 7 conditional expressions and 103 array subscript sites. It checks
public argument requirements at internal calls and treats the 22 external
callees as a boundary. These are static counts.

Each function has a separate certificate. A source declaration gets a slot.
Slots 0 and 1 represent opaque private data and observations. A rule records
a destination and **all required dependencies**, including the old value for
compound updates. Branch predicates, short-circuit guards, index and pointer
expressions, member bases and required public call arguments are observations.
The checker propagates private dependencies through assignments to a fixed
point across all paths. Loads through pointers are opaque, with the explicit
exceptions below. This overapproximation avoids relying on a particular
sequence of loop iterations. The checker rejects private dependencies reaching
observations outside the event policy.

[SourceFlow.lean](../proofs/SourceFlow.lean) checks the rule format and proves
one-step preservation. Each instruction computes a value from its listed
slots and a shared environment event. Only observations affect the next
control location. Induction gives equality of each finite trace prefix for
any control graph covered by a checked certificate. Lean checks all 975 rules
with kernel reduction. `sourcePrefixes` applies to each of the 30 certificates.
The graph coverage premise, choice of events, low initialization, external
contracts and fidelity of the Clang-to-rule mapping remain trusted. Lean
does not execute the C abstract machine or prove a compiler refinement.
In particular the per-function argument and return checks are performed by
the extractor, outside the Lean theorem.

## Public values and events

- Public inputs include the mode, message, lengths, tag, budget, limit, public
  key and the memory layout. Pointees are private by default. The size table is
  immutable. The public matrix expansion assumes the same stream from the
  same public seed. The remaining budget is public and its updates are tracked.
- Assume matching statuses, output lengths, handles and allocation addresses
  at provider boundaries. The model includes call arguments such as addresses
  and lengths. It excludes the internals of libc, OpenSSL, the RNG and allocator.
  The key material, samples and intermediate polynomial values are private.
- There are ten explicit source sites for nine decision kinds. Key expansion
  and encoding expose their result. The attempt exposes buffer completion
  at its return and its status to the retry loop. The final comparison exposes
  equality. Recovery exposes two sign choices and the zero-magnitude,
  interval and carry decisions. These decisions also apply when the signer
  checks a candidate **before** publication. No candidate byte array is
  silently reclassified as public.
- In particular the theorem conditions on the retry history and the decisions
  taken on errors. It gives no proof that their distribution is independent
  of the key. A whole-signer constant-time claim would exceed this result.

Instruction latency, compiler transformations, speculation, cache behavior
beyond modeled addresses, contention, faults, power and electromagnetic
emissions are outside this model. Defined behavior and the API's disjoint,
live buffers and exclusive ownership are prerequisites. WP covers the
separate obligations listed in [the C guide](README.md).

## A single attempt

The extractor computes all 16 library functions reachable from `attempt`.
It requires that their only explicit decision release be the buffer-complete
selector, then checks its form in the final C return. Both successful and
ordinarily rejected trials take the same arm. The candidate acceptance bit
is private inside this group. The caller consumes it as a status. Under the
model's assumptions about inputs, addresses and provider events, the local
trace comparison for two nonfatal trials therefore needs no equality of
acceptance bits. The C contract also proves the same exact scan totals on
both nonfatal outcomes.

## Calls and retry counts

[CallTraces.lean](../proofs/CallTraces.lean) extends the single-procedure
theorem across activation records. Control can switch between registered
functions. Transfers into public slots require public sources. The theorem
allows arbitrarily many calls and returns within any finite prefix. Its input
is an abstract graph with checked local rules and transfers. Extracting and
proving equality to a complete C control graph remains a separate task.

[RetryObservation.lean](../proofs/RetryObservation.lean) counts the existing
finite tape enumerator, including unused suffixes. For a fixed rule and
independent uniform draws from the same finite alphabet, the weighted count
of terminal runs factors into a one-trial terminal count and a function of
the alphabet size, retry count, cap and the chosen observation of attempts
used. The observation may select any subset of attempt counts.

Consequently, if two rules have the same one-trial retry count on the same
alphabet, their attempt-count distributions coincide conditional on any
chosen terminal classes of positive mass. These classes can select a particular
released value or a fatal return. Exhaustion uses the full available budget.
This concerns the charged loop only. It establishes neither equal per-key retry
rates nor equal error causes, decoding decisions, or physical timings.

## Successful decoding

[RecoveryDecisions](../proofs/RecoveryDecisions.lean) reconstructs the five
decoder decisions from a successful result. A nonzero coefficient in the
lower half of the digit range is negative, and the upper half gives the
positive coefficients. Magnitude rejection and final carry rejection do not
occur on success. The theorem derives each sign from the **returned bytes**
by uniqueness of the bounded radix expansion. It covers different responses
that decode to the same bytes. [RecoveryLayout](../proofs/RecoveryLayout.lean)
uses the field reader, tag tables and extracted expressions in both modes.
Run the source checks in the C guide alongside Lean.

The [candidate proof](candidates.md) derives the recovery guarantee before
publication, even when the provider will decline a candidate. The paired
job theorem derives matching recovery decisions and comparison behavior
over charged attempts under matching trial classifications and provider
outcomes. The [lifetime result](lifetime.md#what-an-observer-can-see) adds the
constructor branches and workspace cleanup observations. The
[memory proof](memory.md) also lifts the ordered byte writes to WP addresses
for the signature and commitment at a fixed workspace base. The distribution
of the trial classifications remains open. The
general source extraction policy stays conservative.
