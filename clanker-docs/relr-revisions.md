# Relinking from object revisions

[Revision.from_bytes](../verification/RelrRevisionRollback.lean) starts
with the linked bytes, the original object bytes and a list of new object
sets. It needs no caller-provided slot list, symbols, relocation edits,
table capacities or expected outputs. Its two initial checks are executable.
For every accepted starting point and **every finite list of revisions**,
the resulting file parses and produces the predicted values and visit
counts of the latest accepted source. Any independently audited fresh
link of that source gives the same observations, even at a different bias,
with a different packing choice and a different order of contributions.

The executable is `Relr.Revision.relink` in Lean. It generates a minimal
set of incoming records, tries sparse replacement and uses the two original
table extents as reservations throughout. It returns one decision per input
revision. If every revision is skipped or refused, the result equals the
entire original byte array.

## Following a revision

1. [Recover the starting state](../verification/RelrRevision.lean).
   `Raw.inspect` recovers the source-order witness. The dynamic reader
   locates all four table address and size values. `Metadata.recovered`
   shows that these executable projections produce a valid checkpoint,
   including the original RELA row order. The starting guard checks the
   optional count and header ranges.
2. [Generate a request](../verification/RelrRevisionPlan.lean).
   Resolve the new object recipes against the original symbol placements.
   Check that each site is distinct, representable and covered, that the
   requested fixed words are already present and that the reservations
   respect mapping and separation rules. An unsupported change, malformed
   input or unsafe placement yields a skipped job. It issues no edit.
3. [Predict the outcome](../verification/RelrRevisionHistory.lean).
   The forecast uses only the prior logical state and the request. It
   checks readability and counts the packed and explicit bytes needed.
   If either reservation is too small the previous source stays live.
   The next request is checked against that same state.
4. [Execute the edit](../verification/RelrRevisionProof.lean).
   Reopen the current bytes. Run the translated Rust table reader, RELR
   transaction and RELA writer. The [ordering proof](relr-order.md) covers
   the relative prefix and the [sparse proof](relr-sparse.md) covers the
   holes and donors. A completed refusal preserves all bytes, even when
   tentative packed addends were staged before the residual table failed.
5. [Reparse and load](../verification/RelrRevisionExecute.lean).
   The final parser reads the dynamic tag triples and both payloads again.
   The observer counts visits and reads each requested source word. A
   fixed word is compared verbatim. For a pointer it subtracts the runtime
   anchor modulo 2⁶⁴. The complete vector equals the prediction computed
   solely from the surviving source object bytes.

## Independent choices and restart

The more general `Revision.end_to_end` accepts a reservation pair per
revision, a choice of full, [whole-object](relr-planner.md) or minimal
generation per job, and a writer policy
that can examine the file before each attempt. Different policies can
produce different RELA row orders. The report log, live revision and
observations agree. For a fixed policy and generated requests, every
permitted worker schedule produces the same bytes.

`Revision.restart` lets a run stop at any source boundary. The intermediate
and final files each carry their own certificate. Resuming the remaining
requests from the intermediate bytes produces the same final file under a
new worker schedule. The interpreter advances its edit index only for
issued requests, including refusals. Unsupported jobs advance the source
index alone. [Cold restart](relr-cold.md) covers the file and header
invariants. Crashes during a write are outside this theorem.

`Revision.equivalent` also works in reverse. Two certified executions give
equal observations exactly when their object-only predictions agree.
[Raw.reusable_exact](relr-raw.md) applies a related test to an existing
audited image when origin and sites remain fixed.

## Scope and cost

The initial file must pass the strict mixed little-endian x86-64 audit
with both tables present, the exact relative count if present and the
[documented object format](relr-corpus.md#scope). No ordinary data,
symbol or layout edits are synthesized. The starting file supplies the
placement for subsequent source resolution. The dynamic parse conclusion
does not imply that a static output symbol table survives arbitrary
placements. A skipped job may need a fresh link in a real linker.

[Delta.minimal](relr-source-edits.md) bounds incoming relocation records
and packed addend stores among successful relocation-only patches
realizing the same representation. It does not bound total table bytes
or time. The planner and policies are Lean programs. Actual Rust code
is connected through selected compiler translations and differential
checks. The [translation assumptions](relr-pipeline.md#crossing-the-rust-boundary)
include compiler fidelity, allocation, iterator and stable-sort contracts.

Two proved execution shortcuts keep the checks practical.
[Cold.arrayRun_exact](../verification/RelrRevisionStore.lean) uses an
array to apply scheduled writes. [Elf.replay_exact](../verification/RelrRevisionLoader.lean)
computes each loader write once and forwards its value to later reads,
even for overlapping operations. Neither changes production Rust.

## Reproduction

Run `scripts/check-relr-proof.sh --images` with the
[Linux prerequisites](relr-files.md#reproduction-and-evidence).
[The revision fixture](../verification/RelrRevisionExamples.lean)
uses eight real linked files. Its full, object and delta paths each issue nine
requests, skip one malformed input and retry two capacity refusals.
It compares each result to a fresh link, checks an all-refusal history,
compares restarted and uninterrupted execution, and independently audits
the final image produced by `relink`. The [raw corpus](relr-raw-corpus.md)
also exercises the production drivers' distinct policies for failed links.
