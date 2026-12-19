# Writing packed fields in modes 44 and 65

For a zeroed destination, writing the fields in order produces precisely
Lean's little-endian bytes. Reading back any field after the last write gives
its low `bits` bits. On an arbitrary destination the operation ORs those
bits into the existing data. In either case it preserves every bit outside
the field, even within the first or last byte.

For example, in mode 44 the first response occupies bits 0 through 17.
Its last two bits occupy the bottom of byte 2, counting from zero within
the response. The next response starts at bit 2 of that same byte. The
second write must keep the bottom two bits for every possible first value.
The [shared bit theorem](../proofs/WriterStep.lean) covers this case and
every other alignment used by the two callers.

| Mode | Destination | Fields | Bits per field | Byte offsets, inclusive |
| --- | --- | ---: | ---: | --- |
| 44 | Signature response | 1,024 | 18 | 32–2,335 |
| 65 | Signature response | 1,280 | 20 | 48–3,247 |
| 44 | Commitment in hash input | 1,024 | 6 | 64–831 |
| 65 | Commitment in hash input | 1,536 | 4 | 64–831 |

The response writes leave the seed and hint area alone. The commitment
writes leave the digest alone. The zeroing and final masking passes in
`finish_trial` have their own effects on the suffix.

## How to review the argument

1. Compare [put_field](../reference/checks.h) with its
   [ACSL contract](checks.h.acsl). Frama-C WP checks the allowed byte range
   and three equations against the C body. Each touched byte equals its
   entry value OR the corresponding byte of the shifted, masked word.
   The second and third equations use the same strict thresholds as C.
   WP also checks the initial zero-fill loop in `finish_trial`. The
   commitment buffer uses the external [clear_bytes contract](include/memory_model.h).
2. [The extractor](../tests/source_writer.py) checks the pinned Clang
   trees in both modes, including the pointer movement, integer promotions,
   casts, conditions, caller loops and dimensions. It emits the ordered
   [byte indices and OR operands](../proofs/WriterSource.lean).
   [WriterStep](../proofs/WriterStep.lean) proves the shift bounds,
   byte values and bit preservation. The offset product must fit 32 bits.
3. [WriterContract](../proofs/WriterContract.lean) transcribes the three
   equations and the allowed range into Lean. `postIff` proves that this
   relation holds exactly when the output equals execution of the extracted
   stores. `contractPack` applies to **any** sequence satisfying the relation.
   It proves packed byte equality, readback and preservation of surrounding
   bytes. Comparing the ACSL and Lean statements is a manual review step.
4. [WriterSequence](../proofs/WriterSequence.lean) proves the accumulated
   OR law on arbitrary initial bytes. [WriterArray](../proofs/WriterArray.lean)
   proves that finite arrays realize the functional memory model, with a
   separate proof that all touched positions are in bounds.
5. [WriterModes](../proofs/WriterModes.lean) instantiates all four layouts
   and proves the row and column loop visits the consecutive field indices.
   `packetEq` connects the writes to the candidate's final mask, including
   rejection. `beforeVerification` transfers the recovery guarantee for
   candidates reaching verification. [WriterReadback](../proofs/WriterReadback.lean)
   connects the extracted reader and writer. For canonical input words,
   `highFromWords44` and `highFromWords65` connect the extracted high-part
   calculation and stores to the two Lean challenge hashes for any common
   hash source.

## Observation and trust boundaries

For the same base, starting index, width and count, `locations` gives the
same ordered byte positions for any field values and prior memory. A shared
byte appears again when the next field visits it. The two conditions depend
only on width and position. This result concerns source-level byte accesses.
It makes no claim about instruction timing, hardware leakage, the retry
schedule or the hash implementation.

The [intermediate memory proof](refinement.md#signing-byte-operations)
derives the per-field postconditions and the old value of each shared
byte from a typed chunk. The comparison records every destination load
and store in both builds.

WP and Lean run separately. The source translation, interpretation of
pointer and loop operations, ACSL transcription, external contracts and
[arithmetic assumptions](README.md#assumptions) remain trusted. The caller
models take the response coefficients and commitment words as inputs.
The [finishing proof](hints.md) now derives the hint bytes from the
residual inputs. Proving how the full C signer computes those inputs
remains open.

## Reproduce

Follow the [verification commands](README.md#reproduce).
`python3 tests/source_writer.py` checks regeneration in both modes.
`sh proofs/check.sh --wire` includes [16 complete buffer comparisons](../tests/writer_path.py)
between the C writer, Lean finite arrays and an independent bit-at-a-time
encoder. Each layout uses zero, all ones and patterned words on cleared
storage, then patterned words on occupied storage. The comparisons include
the bytes before and after the destination. The independent
`sh tests/field_conformance.sh` sweep checks every representable value at
eight positions for each of seven supported widths.
