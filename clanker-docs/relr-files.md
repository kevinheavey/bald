# From RELR edits to mapped ELF bytes

[The combined theorem](relr-pipeline.md) connects checked input objects to
repeated mixed-table edits and cold restarts.

Two results answer different questions.

* [EndToEnd.publication](../verification/RelrEndToEnd.lean) predicts the outcome
  of a sequence of edits before seeing any output. It connects an existing
  ELF64 little-endian table to a physical write queue, a fresh directory
  scan and a byte-addressed loader.
* [Elf.audit_sound](../verification/RelrComparison.lean) checks an actual
  linked file given its intended fields. The certificate predicts the
  observable result for every bias and every permutation of the relative
  relocation operations, including mixed packed and unpacked tables.

Both build on the [codec and logical history proofs](relr-proof.md).
All general statements below concern Lean definitions. The Rust proofs
and differential runs describe the evidence for the implementation.

## What the history theorem establishes

Start from a file with a valid checkpoint, a visible RELR table and
the existing pair of dynamic tags. Pick any finite list of admissible
requests. A request may be refused, change field values, replace the
site set, or move the table over part of its former location.

1. The logical forecast determines every decision. Reading the preceding
   file from scratch on every request gives the same decisions. The last
   cold read recovers the exact predicted table and application words.
2. Every permitted schedule produces the same file. For every byte offset,
   the entire ordered list of values written there equals the independently
   forecast list. The last write wins. An untouched byte retains its
   initial value, including stale bytes after a table moves or shrinks.
3. Applying edits directly at virtual addresses gives the same result
   as editing the physical file and then mapping its segments. This
   equality holds at every virtual byte before and after applying the
   loader bias. Each live site is visited once, all other sites zero
   times, and all modeled words equal the pointwise reference.

The caller fixes the program headers, dynamic region and application
slots. The initial directory must contain the expected tag pair. Requests
must retain those keys, keep fields and reservations clear of the directory
and meet the mapping and size conditions. Failed edits can still occur
for unreadable tables, unavailable sites or insufficient room. The
model takes other layout constraints and removals as inputs. It covers
the RELR stage of replacement. The separate image checker also handles
symbol-free relative records left in REL or RELA.

### Storing a queue

[RelrStore](../verification/RelrStore.lean) models each write as an
offset and a list of bytes. The sweep considers any permutation sorted
by starting offset. Its proof allows arbitrary ties. When a new write
starts below the furthest end, it meets the write responsible for that
end. Any other earlier interval that still reaches this start has already
met another write. The sweep therefore leaves only isolated writes in
the parallel phase.

For each byte, at most one parallel piece can touch it. Splitting an
isolated write preserves its exact effect. Any permutation of those pieces,
followed by the overlapping writes in input order, preserves all per-byte
events. The result allows an arbitrary positive chunk size. The Rust
writer uses 2 MiB and dispatches at 4 MiB of isolated data.

**Failure has two meanings.** A rejected edit issues no new writes. A
low-level store given an invalid queue can have copied earlier pieces
before reporting the error. `store_error` describes the completed prefix
in the chosen order. `staged_replay` shows what a caller gets if it
discards the failed candidate. This does not imply filesystem atomicity,
durability or an ordering guarantee for in-flight worker failures.

[RelrFileHistory](../verification/RelrFileHistory.lean) proves that
the publication plans it issues are in bounds and contain valid bytes.
`scheduled_loader` covers either word width and byte order for placements.
Incremental replacement is ELF64 little-endian. `materialize_step` and
`loadArray_exact` justify using finite arrays during executable replay.

### Mapping and reopening

[RelrMapping](../verification/RelrMapping.lean) distinguishes finding the
first file-backed byte from certifying a whole range. The latter checks
nonwrapping extent arithmetic, containment within one file-backed segment
and file size. With well-formed separated loads, translation preserves
disjointness. The zero-fill tail reads as zero in memory and has no file
offset. The module also treats the priority of existing mappings over
added areas.

[RelrMappedHistory](../verification/RelrMappedHistory.lean) derives the
separation and bounds obligations for the physical proof from checked
virtual ranges. [RelrDirectory](../verification/RelrDirectory.lean)
rescans complete dynamic rows, stopping at the first null and using the
first matching key. Its cold reader takes the region and segment metadata
as parameters. It does not take cached tag values. The image checker
below reads program headers itself and rejects duplicate dynamic keys.

## Checking a linked image

[RelrElf](../verification/RelrElf.lean) reads a byte array. It checks the
ELF class, machine, program headers, PT_LOAD ranges, PT_DYNAMIC mapping,
tag sets, entry sizes, table bounds, relative relocation types and counts.
The supported input is a relative-only little-endian i386 or x86-64
ET_DYN fixture. The reader has no section-name or symbol-table lookup.
It checks the exact packed sites, all residual actions, mapped initial
values, field separation and table presence. For Bald it also requires
the paired encoder's exact bytes with trailing padding and an ELF64
incremental readback. GNU ld may choose another valid packing.

[RelrMixed](../verification/RelrMixed.lean) checks a sorted source
manifest against the full multiset of relocation operations. An i386 REL
or RELR operation reads the addend from memory. An x86-64 RELA operation
uses the explicit addend even if the old destination word is different.
The check rejects extra, missing and duplicate operations.

[RelrChecked](../verification/RelrChecked.lean) lifts that result to
actual byte reads and replacements over mapped virtual memory. The
loader never consults the manifest. It preserves every byte outside the
relocation intervals. Exchanging two independent operations preserves
all bytes, so any interleaving of the tables produces the same final
memory, even for reads spanning a field boundary.

[RelrComparison](../verification/RelrComparison.lean) observes visit
counts and final words in source order. Constants are read verbatim.
Pointers are compared modulo the target width relative to the runtime
address of a common target symbol. The anchor and field addresses may
move independently on each link. Equality of the reported vectors is
equivalent to equality of those observations at **any two load biases**.
This gives a check across fresh links, replacement links, packing modes
and linkers. It assumes the manifest correctly associates the fields
and anchor with the source. It makes no claim about symbol resolution
in general or arbitrary platform loader behavior.

## Moving layouts

[RelrConvergence](../verification/RelrConvergence.lean) covers layouts
that keep a table and carry each new reservation into the next attempt.
Suppose every placement has at most C distinct valid sites, the initial
reservation has S slots, and other layout conditions block at most B
passes. At most **max(C − S, 0) + B** passes can be refused. Every
RELR-only refusal grows the reservation by at least one slot, and the
encoder never needs more than C slots. The sites need not stay fixed.
The next pass suffices and only its words reach the loader.

The Rust [moving-placement test](../crates/bald-output-dyn-relocs/tests/relr_publication.rs)
attains this bound on 9,826 combinations of widths, site limits, starting
reservations and external refusals. It drives settlement directly.
The production layout loop has a 16-pass budget. The theorem gives a
sufficient condition for that budget and leaves convergence of unrelated
sections open.

## Reproduction and evidence

Use Lean 4.36.0 and the [pinned Aeneas and Rust toolchains](relr-rust-encode.md). The image run
needs x86-64 Linux with GNU as, GNU ld.bfd with i386 support, Python 3.10
or newer, glibc's system interpreter and executable temporary storage
supporting file leases. Set TMPDIR to a suitable filesystem when working
on OverlayFS. [Lean image proofs](../.github/workflows/lean-proofs.yml) runs the image check.

```sh
scripts/check-relr-proof.sh
scripts/check-relr-proof.sh --images
scripts/check-relr-aeneas.sh /path/to/aeneas
cargo test --profile ci-test -p bald-elf-replace-image --test relr_mapping
```

The first command builds the theorems, checks dependencies for unexpected
axioms and runs the portable Rust comparisons. After compiling the shared
modules through `RelrObjects`, the script compiles the remaining RELR and
linker modules in parallel. On four local CPUs this cut compilation from
133 to 86 seconds. All 149 compiled modules matched byte for byte.
The second command includes the first and adds the linked images. The
local runs covered the following.

| Check | Evidence |
| --- | --- |
| [Write scheduler](../verification/RelrWrites.lean) | 2,025 queues and 27,290,833 bytes, including 769 queues rejected before the first copy. Large outputs use a proof of constant spans at every input boundary. |
| [Physical rewrite](../verification/RelrFileReplay.lean) | 48 successive 20,480-byte snapshots, 216 ordered writes, 516 reopened records. The 36 publications and 12 refusals start from one padded image. |
| [Linked files](../verification/relr_images.py) | 38 normal and six stress states, 440 images, 169,960 fields and 52,340 relative relocations. The stress cases have 1,053 fields each. |
| System execution | 264 x86-64 images ran under the system interpreter. The 176 i386 images were checked from bytes without execution. |
| [Image controls](../verification/relr_corrupt.py) | Both widths exercise load and tag corruption, missing or extra operations and incorrect addends. Section metadata can be removed. Altering an explicit RELA destination before loading is also accepted. |

[X178–X182](relr-rust-decode.md) now use the extracted program
header and dynamic row readers with arbitrary record counts under the
reader bounds. The [file extent proof](../verification/aeneas/RelrLoadMap.lean)
shows both the exact returned bytes and the distinction between file and
segment bounds. Native tests check the returned pointer. Allocation, arbitrary-length standard library
sorting, actual Rayon execution and operating system I/O remain trusted.
These proofs and replays give evidence for Rust correspondence at several
interfaces. They do not translate the whole Rust program into Lean.

### Cost of proof hooks

At the time of this comparison the writer shared its sweep, chunking,
ordered iteration and checked copy with the bounded model. Relative to `8e91defa8d`, all disassembled instruction bytes in
the optimized x86-64 replacement ELF object matched under Rust 1.100.0
with one codegen unit and LTO disabled. A separate release ThinLTO driver
combined 120,000 overlapping word writes and a 6 MiB isolated write into
an 8 MiB file. The entire executable `.text` and output fingerprint matched.
The comparison is specific to that compiler, target and driver.
