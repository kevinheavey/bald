# From input objects through repeated ELF edits

[Relinking from object revisions](relr-revisions.md) extends this proof by
deriving the initial checkpoint and subsequent edits from raw files.

[Relr.Pipeline.from_objects](../verification/RelrPipeline.lean) starts
with a successful check of five input objects against a mixed, little-endian
ELF64 image. It connects two questions. Did the link produce the right
values for these objects? If the replacement linker subsequently edits this
image, which bytes will it change and what will a loader see?

The first answer depends on the input object bytes alone. Each constant has
zero visits and its original value. Each pointer has one visit and the
predicted displacement from the runtime anchor. The linked file supplies
placement. It can even put the input contributions in a different order.

The second answer depends on the starting checkpoint and future requests.
The proof derives the checkpoint from the checked file. A logical forecast
then determines the reports and relocation effects for **any finite list**
of admissible patches. In particular, a failed edit can be followed by
another edit on the reopened file. No assumption says every request fits
or every published bitmap can be decoded by the replacement reader.

## What composes

| Step | Evidence |
| --- | --- |
| Predict the initial observations | [Object reader](relr-corpus.md) and [linked file checker](relr-files.md) agree in source order at every load bias and relocation order. |
| Recover the starting state | [Parsed checkpoint](relr-parsed.md) derives both tables, mapping, field addresses and dynamic slots. |
| Recover implicit addends | [Rust reader](relr-rust-decode.md) follows the mapped bytes and interprets signed words. |
| Decide and stage a patch | [Transaction](../verification/RelrRustEdit.lean) uses the [public encoder](relr-rust-encode.md). Unmapped targets and insufficient space preserve the caller's exact queue prefix. |
| Publish and reopen | [History](../verification/RelrRustHistory.lean) relates the physical write trace to the forecast. The last write to each byte wins under every supported schedule. Header preservation allows a new byte array to be parsed after each attempt. |
| Choose a writer | [Mixed histories](relr-dual.md) allow the choice of sparse compaction or full rebuild to depend on each successive file. Row order may differ. The application words and visit counts agree for every permutation of the load operations. |
| Check the Rust implementation | [Kani and native replay](relr-mixed-kani.md) cover Rust table operations, including cases with nonrelative records outside the general loader theorem. |

The separate [settlement and section writer proof](relr-rust-encode.md)
starts from a placement history. The object theorem requires the finished
file to pass the audit. It does not assume that section writing alone
establishes that audit.

[The final observer](../verification/RelrObservations.lean) reads the
actual visit count and word at any application slot. With no visits,
it returns the word unchanged, even if an earlier edit removed a
relocation there. With a visit, it subtracts the runtime anchor modulo
2⁶⁴. Both results equal the same function of the logical forecast.
Consequently two policies can choose different donors, use different
worker schedules and run at unrelated load biases while agreeing at
every slot.

## Crossing the Rust boundary

[The Aeneas job](../.github/workflows/aeneas.yml) extracts Lean from Rust
on each run. The [functional proofs](relr-rust-decode.md#independent-aeneas-proof)
cover the encoder, settlement, reader, editor and both RELA strategies.
[Production graph checks](../verification/aeneas/control/Tables.lean)
follow the calls around the extracted slices. They include both rollback
paths, iterator back edges, table selection and the count tests.

The standalone suite checks the history contracts independently. For example,
[the editor contract](../verification/RelrRustEditMir.lean) represents
the comparison with the machine's relative kind as a Boolean, stores
signed addends modulo 2⁶⁴ and keeps residual records in order. The second
table consumes those residual records. [Native witnesses](../verification/relr_native.py)
compare the compiled code with those contracts and mutate the Rust in
temporary directories. [Seven block certificates](relr-validate.md)
also round-trip directly to the workspace compiler's MIR.

The compiler, Charon, Aeneas, harness boundaries, allocation success and
library contracts including sorting and iteration remain trusted. The
schedule model specifies the allowed ordering of byte events. It does
not verify Rayon, a filesystem or an OS loader.
[RelrCheck](../verification/RelrCheck.lean) checks the transitive axioms
of the main results against Lean's standard three logical axioms.

## Domain and limits

* The [object format](relr-corpus.md#scope) has named arrays and supported
  x86 absolute references. General symbol resolution and arbitrary input
  sections are outside this result. The initial audit also supports i386.
* The combined history uses an accepted x86-64 relative-only checkpoint
  with both tables present. Future requests supply the changes. The
  mapping and application slots stay fixed. Reservations must be in range,
  disjoint from each other and protect the directory. Reopening raw headers
  also requires writes to preserve the ELF and program headers.
* New packed targets must be representable. The number of fields plus
  input records must be below 2⁶¹. Raw image recovery requires 16 bytes
  of headroom in the 64-bit size calculation. Real Rust slices and vectors
  must meet their own allocation and representation limits.
* Updating an optional DT_RELACOUNT requires a consistent count slot.
  The production rebuild and normalized queue have separate trace claims.
  Sparse compaction can change which row holds an explicit addend, so
  cross-strategy agreement concerns relocation effects and decisions.

## Reproduction

Run `scripts/check-aeneas.sh ../aeneas` and `scripts/check-relr-aeneas.sh ../aeneas`
with the [built fork](relr-rust-encode.md#checking-relr-with-the-aeneas-fork).
Run `scripts/check-relr-proof.sh` with Lean 4.36.0 and the workspace
toolchain. Add `--images` on [Linux x86-64](relr-files.md#reproduction-and-evidence)
to build the linker and check both file suites. CI runs `--static` and
`--dynamic` on separate runners. The static job includes RELR traces,
file histories and the combined history audit. The dynamic job checks
the loader, language runtimes and LTO. Use `--images` for a combined
local run so both suites share one build directory and linker. Run
`python3 scripts/kani.py bald-elf-replace-tables` separately for Kani.

The combined local file run checked 3,000 images, 572,904 fields and
152,130 relative relocations. The 1,800 ELF64 programs ran on Linux.
The 1,200 i386 files were checked as bytes. The two suites rejected 84
negative controls and accepted ten positive controls. These counts measure
test coverage. The theorems quantify over the inputs satisfying their
hypotheses independently of those counts.
