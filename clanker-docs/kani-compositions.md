# Composing Kani proofs across linker stages

> **Deleted (2026-12-19):** X03, X06–X09, X19, X37–X38, X63, X65–X67,
> X71–X75, X81, X86–X87, X100, X104–X105, X112, X126–X127, X170, X183,
> X195 and X199–X209 were removed with their Kani proofs, which kept
> their crates over the 1,000-line limit once they stopped using
> `include!`. X14–X16, X26–X27, X44, X110–X111, X148 and X155 followed
> with the remaining proofs that compiled production files through
> `include!`. Their entries below are historical, and
> [the catalog](../scripts/kani-compositions.tsv) is current.

This is a separate follow-up to the [fixed core milestone](kani-roadmap.md).
It keeps the 104-property baseline unchanged. The bounds below are part of
each claim. The original 21 harnesses reached all 61 explicit coverage
goals. The current Kani catalog covers 31 harnesses with 157 goals. Native
tests exercise larger interfaces that the verifier does not model.

## Relative relocations

X01, X02, X04, X05, X10, X11, X68, X76, X77–X80, X129–X132 and X178–X182 moved to
[Lean over Rust extracted by Aeneas](relr-rust-encode.md). Their IDs and twenty-one Rust
edits live in the [RELR mutation catalog](../scripts/relr-aeneas-mutations.tsv).
Run `scripts/check-relr-aeneas.sh /path/to/aeneas` for both overflow
modes. The native replays still exercise the original Rust interfaces.

[RELR loader equivalence across edits](relr-proof.md) connects X01–X09,
X63–X82, X94, X100, X104–X105 and X126–X132 to a Lean proof for
arbitrary finite histories. It describes the Rust proofs and remaining
assumptions.

### Packed and explicit records in the same file

X199–X203 follow ELF64 RELA records through encoding,
binding, the relative prefix, architecture selection and mixed RELR/RELA
application. X204–X208 cover admission, hole filling,
append indices and tail donors during in-place replacement.
The [mixed relocation checks](relr-mixed-kani.md) document the exact bounds
and their relationship to [the general proofs](relr-pipeline.md).

### From a write queue to a reopened ELF

[The file proofs](relr-files.md) cover scheduling, address translation,
dynamic tags and loader effects at byte granularity. They include a
certificate checker for linked ELF32 and ELF64 files.

The former X171–X177 checks covered the overlap sweep, the inverse
of the 2 MiB split, checked copies, last-writer order, partial errors,
disjoint copies and empty appends. See the current
[parallel writer](../crates/bald-parallel-write/src/lib.rs) for the shared implementation.

[X178–X181](../verification/aeneas/RelrLoadMap.lean) check the first
file-backed translation, zero-fill exclusion, disjoint ranges and
exact table slices. [X182](../verification/aeneas/RelrDestinations.lean)
finds the first dynamic entry, including repeated tags. Both searches
now allow an arbitrary number of records under the reader's bounds.
The [header round trip](../verification/aeneas/RelrLoadPair.lean)
connects the writer to the next lookup. The [native tests](../crates/bald-elf-replace-image/tests/relr_mapping.rs)
check pointer identity and the full parser. The former X183 recovered
two mapped addends from a literal and bitmap.

### Induction across words and publications

X76 and X77 prove that [published bytes](../verification/aeneas/RelrEndian.lean)
in either byte order give exactly one loader visit per distinct input site.
The [ELF64 cursor](../verification/aeneas/RelrCursor.lean) proof covers
every word and prior cursor, including rejection without advancing.
[X78 and X79](../verification/aeneas/RelrStreamHistory.lean) compare every
decision and byte reservation against a separate forecast. Full placements
support either word size and byte order. A patch reopens a little-endian
ELF64 snapshot of the prior publication. At the end, decoding the selected
table gives the predicted visit count and loaded value for any bias.
The faults accept a retry and negate a staged addend.

[X80](../verification/aeneas/RelrRanks.lean) counts sites below and at
or below the watched address. Adjacent exchanges preserve both counts.
The extracted sort constructor preserves these ranks and they classify
every output position under the standard library's sorted-permutation
contract.

The original X81, X82 and X94 checks covered paired scans, stores and the
writer loop. The [writer proof](../verification/aeneas/RelrWrite.lean)
now follows the loop over an arbitrary reservation, including padding
and bytes outside the reservation, with a mutable slice as the output.

X100 checks both loops in the [RELR encoder](../crates/bald-elf-relr/src/lib.rs)
by induction on completed scans. Every scan that consumes sites produces
one word in order. Kani checks the word at any output index, strict
progress on both back edges and complete consumption at exit. The
proof abstracts scan
results and vector storage. The replay forces the lowest payload bit
on in every bitmap, preserving the tag and word count.

X104 and X105 check the
scan results used in X100. X104 consumes exactly the literal and its
duplicates. X105 stops before the first site outside the bitmap and
checks the entire payload and cursor advance. Each iteration uses a
concrete slice of up to two sites at a symbolic position. The proof
assumes standard slice indexing and sorted, even, in-width input. The
mutations skip a site after a duplicate and end a paired scan early
once the index exceeds 65,535.

X126 and X127 check the
encoder and a loader together. At every loop head a site in the consumed
prefix has either been visited once or has a pending bit. The loader
observes only pushed words, with a wide cursor. The same assumptions
about sorted input and indexing apply. The faults alter a literal
address and force the highest payload bit.

### Encoding and writing

The historical X128 proof followed
one word of the production writer through target byte order, loader
visits and bias addition. It checks the incremental reader on ELF64
little-endian data, including refusals in long padding runs. The
mutation moves a decoded slot back by one.

[X129 through X132](../verification/aeneas/RelrRowHistory.lean)
check a little-endian RELA row and when swapping two rows changes a
loaded word. Two different addends must target the same mapped word,
survive all later writes and reach publication. The faults negate an
addend, clear its low byte, admit a symbol reference and reject an
exact fit.

[X01 and X02](../verification/aeneas/RelrPairs.lean) pass two arbitrary
even addresses of the target width through the extracted encoder, borrowed
settlement and section writer. At offset eight with zero or one spare word,
`pairSection` proves the exact bytes of the entire file and the ordered,
duplicate-free loader visits. The encoding needs at most two words. The
proof covers every file of at least 32 bytes. The old harness used 48.
Like the other encoder proofs it assumes successful allocation.

The [native test](../crates/bald-output-dyn-relocs/tests/relr.rs) enumerates every list of up to three sites over nine
addresses per width. All 3,280 writes matched. All 1,638 short sections
were refused with no bytes changed. Replacing the padding word with zero
failed the padding assertion. The wide reader permits a cursor beyond the
address limit after the last bit. The incremental reader is stricter.

### Layout retries

[X04, X05 and X68](../verification/aeneas/RelrSettlement.lean) check the
production decision with arbitrary reservations and current vectors up to
the 64-bit host allocation limit. `retryBitmap` feeds the actual ELF64
encoder's words into two passes with independent slots 1–63. It checks
growth, spare capacity and the exact second bitmap. `emptyAfterRetry`
distinguishes a removed section from an empty one. Other tables supply a
single fit decision. Convergence of the outer 16-pass loop is outside
these claims. The [native tests](../crates/bald-layout-settle/src/relr.rs)
exercise both outcomes and reservations one byte short in each width.

### Which sites enter RELR

[One x86-64 PIE input](../crates/bald-relr-collect/src/packing.rs) has
a prefix deletion and an 8-bit original offset, deletion size and placement
shift. The harness compares the collector's section and coordinate checks
with the RELA writer's decision and independent arithmetic. It varies
alignment from 1 to 8, SUBALIGN from unspecified through 1, 2 and 4, and
the relocation width. It supplies untagged base-relative binding.
The three covers distinguish an odd original offset that becomes even,
SUBALIGN(1) suppression and an odd remapped offset at an even address.

Requiring only one of the two alignment checks failed the native test.
[Full PIE links](../crates/bald/tests/elf_dynamic_links/packed_dynamic_relocations.rs)
check the ordered sites, the remaining RELA records and all three dynamic
tags after a same-size move, with and without a GOT slot. A script can
remove every packable site. Another places two sites at a base of
2⁶⁴ − 512. The addresses fit but the next bitmap cursor overflows.
Incremental rewrite refuses before queuing writes and accepts the same
layout eight bytes lower. This is a linker-script test, with no assumption
that a host loader maps these addresses.

### Two edits to a packed table

The rewrite proofs supply
a parsed dynamic table and a single linear file mapping. They change A,B
to A,C and then B,C at three fixed adjacent addresses. The first table
moves in the file. The second edit consumes the first edit's decoded
words. Each edit checks the table extent, both dynamic updates and a
symbolic signed addend. A separate deletion check empties the table and
retains an odd, symbolic or non-relative RELA record. Pushes must fit their
preallocations. A lemma checks the sort replacement against the library
for zero, one or two arbitrary u64 values.

An independent check uses the two-site encoder specification with zero
or one trailing padding word. The incremental reader accepts exactly when
every cursor fits in u64, including a direct increment and the full window
after each bitmap. The [native test](../crates/bald-elf-replace-relr/tests/history.rs)
parses complete ELF64 fixtures again after applying the writes. With only
eight bytes of room the helper fails before queuing table or tag writes.
Both exhausted room and a missing mapping restore the original queue
of writes. A subsequent retry can reuse it. Faults that retained the
old site or zeroed its replacement addend each failed the comparison.

The [capacity test](../crates/bald/tests/elf/replace.rs) grows a four-site
input to 9,000 ten-byte strides. The data fits while the RELR table runs
out of space. The caller must report that exact refusal, leave the original
open file unchanged and publish a full link equal to an uncached link.
This is a native regression for the caller's discard behaviour.

### Authenticated relative relocations

[Two identical data records and a file-backed GOT record](../crates/bald-pauth-relr/src/partition.rs)
exercise the AArch64 planner, reservation, RELA filters and final place
writes. Signed 64-bit addends determine eligibility. Packed records count
with multiplicity while each address occurs once. The top 32 bits preserve
the signing schema in either byte order. The GOT moves without changing
the reservation. A separate history shrinks the partition by crossing a
signed 32-bit limit and checks permanent RELA fallback even after rebound.
[X10](../verification/aeneas/RelrAuthPlan.lean) follows the plans across
a shrink and rebound. [X11](../verification/aeneas/RelrAuthJoined.lean)
checks every byte of the final image after relayout, including the gap and
unused table space. The [native tests](../crates/bald-pauth-relr/src/partition.rs)
also catch stale words, a lost schema bit
and counting unique sites as removed records. The input starts after symbol
evaluation. Layout traversal, incompatible duplicates and final RELA byte
serialization are outside this result.

## GNU lookup through ELF headers

[Two definitions of A](../crates/bald-dynamic/tests/headers/lookup.rs)
carry arbitrary values through a fixed little-endian ELF64 section table.
The production readers locate the version indices, symbols, linked strings
and GNU hash. The query must use the hash and find the correct row and
value or no visible definition. The proof varies weak binding of the first
definition and version hiding of both. It supplies the serialized bytes.
The [native round trip](../crates/bald-layout-dyn-info/src/dynsym/lookup.rs)
also constructs and orders the symbols, writes the tables and uses the
shared-object parser. It checks seven queries in 64 cases and exercises
a bad string link and a short version table. A stale offset failed the
comparison. This extends the [GNU ordering work](kani-gnu-lookup.md) on
a specific fixture. It does not cover arbitrary program or section headers.

## Preview and publication

[Publication](../crates/bald-elf-incr-endbr/tests/kani/publication.rs) and
[preview](../crates/bald-output-patch/tests/fields.rs) meet at a one-file
plan for an eight-byte absolute field at byte 193 of a 202-byte x86-64
image. An unchanged field contributes no section. A changed field has one
little-endian write. A pending route blocks preview. The consumer starts
with arbitrary old data, covering the result of a previous successful edit.
It compares an arbitrary file byte and any subrange of the ten-byte data
window against wide arithmetic, with eight or nine expected reads to
exercise linear and indexed access. The proof supplies the parsed data
range and restricts validation to the pending-route check and one field.
The index and the match list each hold at most one entry. The proof
asserts that bound at the two sort calls, checks pushes against reserved
capacity and rejects dispatch to other modes. It calls the production
preview and validated write helper. Diagnostics, resource cleanup and
filesystem transactions are outside the symbolic check.

The native test parses the image, validates the complete plan, checks all
66 read windows in each mode and commits twice. It then tries a no-op
and a blocked edit. Dropping the indexed field failed the byte comparison.

[X25](../crates/bald-output-patch/tests/disjoint/mod.rs) adds a second,
disjoint operation. The 23-byte fixture queues the window before the field
even though the field comes first in the image. The first eight window
bytes are protected and the final four must come from the new input.
An arbitrary byte of every nonempty read must match both the applied
image and the independent expected bytes. The proof supplies a validated
fixed window. Its two sorts assert a bound of two entries and compare
and swap those entries. The native case validates the actual plan and
commits three edits, including a field retarget with the same value.
It checks all 300 subranges at both read thresholds after each edit
and refuses an overlap and a pending route.

## Branch reach after inserting a thunk

[One batch](../crates/bald-veneer-islands/src/tests.rs) has an
external call, a backward branch and a call at the exclusive batch end.
Kani varies the first call offset (128 to 380 in steps of four), call gap
(4 to 60 in steps of four), 16 slack values and two ownership cases. It
queries a single bin with three calls and two ordered ranges whose
preconditions are checked. The production ownership sweep, reservation
retry and final slot calculation must keep direct and redirected branches
within the signed displacement range of −128 through 127 bytes.
Kani checks emitted redirect pairs, veneer addresses and targets in
`group_routes` with one serial part, a linear slot map and a checked
two-entry sort. Error construction fails the proof. The
native fixture also constructs the bin and checks published lookups.
Whole-image routing remains outside the proof.

## PDB streams through the MSF directory

[The fixture](../crates/bald-pdb-msf/tests/directory.rs) uses eight real
512-byte pages. One arbitrary 513-byte stream crosses a page boundary and
a second has three bytes. The writer emits the image in memory. The test
checks physical page numbers, the directory, unique ownership and the
reader's output at an arbitrary index of the first stream and every index
of the second. A separate proof relates the eleven permitted word reads
to the production decoder over arbitrary input bytes. Each use checks
the actual word before returning the fixture value. The job starts outside
a blocking section and fails if it attempts parallel work. The native
test compares both complete streams, swaps two distinct pages and introduces
a second claim on one page. Swapping preserves ownership but changes byte
order. A duplicate claim must fail the ownership check.

## Section liveness through conditional dependencies

Four sections form a graph
with a group A–B, conditional dependencies B→C and C→D scanned in reverse,
an optional global reference C→A and an optional local reference D→B.
The reference solution relaxes all edges for three rounds. The proof
starts with any of the 16 root masks. The ordinary drain accepts any
subset of live nodes still awaiting expansion, provided the rest have
already contributed their edges. X26 and X27
also split the conditional edges between two groups. The activation
proof checks the newly queued nodes in both scan orders. The fixed
point checks that each order reaches exactly the same least closed set.
The fixture supplies resolved edges and armed frame dependencies.
Kani runs a single batch synchronously and excludes parent recording,
object decoding and parallel scheduling. Native tests exercise 229
admissible worklists, 64 single scans and 192 whole sweeps on the
default pool. The whole sweeps run again with one and four workers.
Five faults failed the assertions. They removed the group peer, dropped
either reference, skipped expansion of D or ignored activation when no
new successor was queued.

## A surviving weak caller after two edits

[The retained-use test](../crates/bald-elf-replace-imports-kept/src/history.rs)
starts with a re-placed entry that records f18 and either f10 or f11.
The next edit drops the old path from f18 to f19. When f10 still wins
binding and its caller survives, the static relocation edge must keep
f19 live. The relocated x86-64 call must then land at its freshly aligned
address. The check decodes the signed displacement independently and
checks both neighbouring instruction bytes. It varies the winning
definition, replacement of the root, direction of the move, a possible
earlier record from a replaced owner and an eight-bit prefix.
Kani supplies decoded facts, the name-to-owner mapping
and the broken old chain. The native test uses the mapped parent table
and rescue cache across 160 cases. Ignoring the retained reference during
weak registration failed the liveness check. Whole-cache parsing and
whole-process execution remain outside the proof.

## Checking complete images over longer histories

These x86-64 Linux runs exercise real linker processes and the
[independent validator](../crates/bald-validate/README.md#checks). They
extend the examples beyond the bounds above. The symbolic coverage
counts stay unchanged. Both the incremental and fresh images have to
validate against the current objects at every stage.

* [Weak caller and GC](../scripts/verify-validator-edits.py) takes the
  surviving caller through ten stages. The callee moves twice, shrinks,
  loses its last root, changes while dead, returns and moves again.
  Restoring the previous displacement at each move must fail, even on
  the move that preserves the program's result. The driver also compares
  fresh Bald and GNU links for the cycle, archive and ownership cases.
* [Field publication](../scripts/validator_edit_history.py) patches an
  unaligned absolute word nine times, including a change of binding with
  a compensating addend and both signed 64-bit extremes. Ten image pairs
  agree byte for byte. A final null link recovers the initial image.
  Eight stale values and damage to either neighbor must fail.
* [Packed relocations](../crates/bald-validate/tests/dynamic_history.rs)
  crosses the 63-slot bitmap boundary, grows a second bitmap, shrinks to
  one word, empties the table and regrows it. The twelve stages require
  one full link, one null link and ten replacements. Fresh placement can
  change when the table disappears. The test compares symbol-relative
  results and runs both images under the system loader. It rejects a
  stale RELA addend, a stale bitmap, changes in
  retired or unused space and a damaged ancestor of a valid final image.

## Rollback and retry

X22 and X23 cover a Mach-O archive with one unlinked member, fixed
names and arbitrary 64-bit content and symbol digests. X23 checks each
call to `Saved::edit` that builds the two undo records. It preserves the
earlier record on the second call. X22 starts with those records, rolls
back two edits to the same member, then accepts a content-only retry.
It checks the member against the last committed name and digests after
rollback and the expected new state after retry. The caller supplies
the refusal decision. The model reserves log capacity and omits final
snapshot destruction. A native test also compares serialized snapshots
with fresh records across an earlier commit, a refusal and a retry,
including linked section data and an unlinked member rename.

X24 carries a six-byte ELF image through two accepted edits of a
four-byte relocation separated by a stale preimage. Any nonempty proper
subset of the four bytes may survive a later overlapping relocation.
The proof checks rejection for a stale surviving byte, applies the
production fragment emitter directly and compares each resulting image
with a fresh overlay. It checks the destination, guards, disjointness
and exact set of changed bytes. The vector wrapper, selection of
relocations and filesystem are outside this model.

## What can survive an edit

The validator checks earlier images in order against their own inputs.
Only the immediately preceding verified image may explain inactive
bytes. For an arbitrary offset, the starting value must be independently
validated or zero. Each subsequent accepted step must validate a new
active value, preserve that offset's previous value or justify a reset.
Induction therefore places no bound on the number of successful edits.
The local checks below have explicit size and layout assumptions.
They do not model arbitrary ELF parsing or prove that all edits succeed.

X28–X36 now run through [Aeneas](aeneas.md) with overflow checks
both enabled and disabled. The [first nine Rust edits](../scripts/validator-aeneas-mutations.tsv)
preserve the original case IDs. Each one must change the result on a
specific input and invalidate the named Lean proof. The
[extraction script](../scripts/extract-aeneas-validators.py) selects the
production items, projects TLS sections to the three fields that the
checks read and gives each of the three TLS error strings a distinct
code. It retains full section records for the history lookups.

* [X28](../verification/aeneas/HistoryBounds.lean) characterizes
  the file suffix after a terminal RELR table, including overflow
  and the correspondence between file offsets and virtual addresses.
  [X29 and X30](../verification/aeneas/HistoryTail.lean) check every
  byte of an arbitrary suffix. A fresh slot requires nonzero active
  length and a clear suffix of that length plus 64 KiB. Otherwise the
  suffix has to match its predecessor at the current table boundary.
  [Induction](../verification/aeneas/HistoryOrigins.lean) relates
  each byte to its most recent active value or a clear allocation.
  The caller supplies the verified active prefix and matching slot.
* [X31](../verification/aeneas/HistoryTemplate.lean) gives the exact
  ranges on either side of a moved TLS template.
  [X32](../verification/aeneas/HistoryPreserve.lean) proves that a
  successful check is equivalent to valid geometry, both images
  covering the load and equality at **every** outside byte. Either
  side can be empty. The native test moves the template four times
  through a 16 KiB reserve.
* [X33](../verification/aeneas/HistoryBounds.lean) gives the checked
  interval after the active unwind rows, including an empty range at
  EOF. [X34](../verification/aeneas/HistoryRetired.lean) accepts a
  valid interval exactly when it is clear or the preceding image
  agrees throughout and contains both section identities.
* [X35](../verification/aeneas/HistoryData.lean) checks the first
  matching section in an arbitrary predecessor list. A gap must fit
  the current data. A nonzero gap needs the exact `.data` or `.rodata`
  family and an identical range in the preceding slot. The native
  tests cover duplicate keys, changed geometry and intervening clears.
* [X36](../verification/aeneas/HistoryJump.lean) decodes a signed
  x86-64 displacement, checks both address additions and compares
  the results of the supplied old and new lookups under exact symbol
  equality. [The routing proof](../verification/aeneas/HistoryRoute.lean)
  connects the approved destination to a direct PLT32 call. Native
  cases use real maps and reject a changed binding or stale destination.

### Properties from historical fixes

The [audit of 100 fixes](kani-regression-audit.md) records the frozen
baseline, individual faults and remaining gaps.

* X37–X38 cover
  placement inside a declared ELF LOAD. X37 checks any allocated member
  after any 128-bit cursor, distinguishing address and file overflow.
  Only TLS NOBITS leaves the cursor unchanged, even across an alignment
  hole (601cbce8a1). X38 follows file-backed TLS, zero-fill TLS and data
  for representable ranges. Both placement paths must use load address
  deltas even when virtual addresses coincide (47917d715d). These proofs
  start with selected members and exclude script parsing and final PHDR
  serialization.

* X39, now the [GotForms](../verification/aeneas/GotForms.lean) and
  [GotRange](../verification/aeneas/GotRange.lean) proofs, classifies plain
  GOTPCREL in a section of any size, at any offset. Only complete eligible
  loads and calls can go direct, and none can use an immediate.
* [X40](../crates/bald-output-apply-x86-64/src/got/proofs.rs) checks
  the cold write after a tentative LEA. A nine-byte window includes two
  arbitrary preceding bytes, a register, the field and a trailing byte.
  Either the LEA gets the exact signed displacement with neighbors intact
  or the original MOV returns intact for the caller to finish (4ab99baeb1).
* X41, now the [GotScan](../verification/aeneas/GotScan.lean) proof, checks when the far scan
  can omit a slot for a legacy MOV, including unknown and absolute targets.
  Every accepted site remains directly writable under any net layout
  drift within ±16 MiB. The proof covers every other kind of load as well.
  It assumes the drift bound and checks a single scan decision, excluding the layout algorithm that moves the sites.

* X42–X43, now the [MachoBranch](../verification/aeneas/MachoBranch.lean)
  proof, decode ARMv7 branches independently for any displacement.
  X42 checks target state, range, alignment,
  predicate and whether the branch writes the link register. X43 checks
  entry selection for imports without offsets, then decodes the emitted
  Thumb-to-ARM veneer through both hops. It includes missing veneers and
  out-of-range hops. Symbol resolution and veneer allocation are inputs.
  The two faults, now `ArmTail` and `ArmImport` in the
  [Lean mutations](../scripts/crates-aeneas-macho-mutations.tsv), reproduce routing and opcode choices from the second
  parent of 32c8bf9b57 before ARMv7 integration.
* X44 compares
  automatic response expansion to a fresh expansion under the final
  quoting policy. Two files, adjacent or nested, supply symbolic option markers,
  payloads and native transport flags under each policy. The proof checks
  stored bytes, spans, order and flags after the actual rollback and
  retry (559efca463). Both passes use the shared traversal on a checked
  three-slot stack. It models tokenization and simple option discovery
  and assumes no LINK defaults.

* [X45](../crates/bald-macho-incr-image/tests/kani/overlay.rs) checks
  the production scheduler and partial copy on two four-byte pages.
  The last page holds one to three bytes as the write limit increases.
  A rejected write must leave the exact first-page prefix already
  committed, if any. The cached slices are supplied directly. The public
  transition now excludes this short-page state (b2a5fe632e).
* [X46–X47](../crates/bald-pe-incr-suffix-order/src/proofs.rs) check COFF names
  containing multiple dollar signs (c0e4723029). For two names up to four bytes
  each, compare replacement acceptance to whole-name byte order with a common
  separator and a retained or removed contribution. A companion checks a 13-byte name
  in the `.registry` run against a retained `m$z` marker. Check every
  three-byte suffix for fit. On rejection or an equal suffix check
  placement, the run bounds and the exact call to widen. This fixes
  the directory to one run and checks widening separately. A native
  test inserts new keys in a 256-byte namespace.
  The split proof checks exemptions and every recovered byte for
  arbitrary names up to 16 bytes, including NUL.
* [X48](../crates/bald-elf-replace-imports-kept/src/rescue/tests.rs)
  starts after an edit breaks the recorded path to f12. The production
  reverse walk must agree with reachability from the surviving roots
  in two unchanged objects. The proof varies a reference from f4,
  whether its owner is recorded and whether a live local section calls
  f12. The caller can have section index zero or one. Kani starts with
  one candidate object, decoded facts and intact parent chains.
  A name match alone cannot keep f12 alive.
  A native test puts an unrecorded candidate before the caller and
  varies the call, root, local ancestor and return edge
  through the mapped parent table and rescue cache. Its 16 cases include
  a detached cycle and a transitive rescue (51df698201).
* [X49](../crates/bald-layout-relax/tests/proofs/lib.rs) compares the RISC-V
  deletion plan with the next aligned address computed from surviving
  instruction lengths. Three calls each lose four or six bytes. One later
  deletion can overlap marked padding. For even bases from 0 to 510 and four or
  eight marked bytes at offset 26 or 30, check refusal or the exact cuts and
  final address. A second layout puts three four-byte deletions on either side
  of the third call. A six-byte gap with only four marked bytes forces
  restoration of that call without reordering the remaining cuts (9e2f8c0545).
* [X50](../crates/bald-pe-range-thunks/src/known/proofs.rs) runs both ARM64
  pruning checks on three 4 KiB outputs, with code on either side of data. For
  one branch vary width, direction, offsets, addend and page-aligned growth.
  Compare the decision with an independent displacement calculation. Also check
  two adjacent TBZ sites at offsets zero and four with independent local or
  cross-output destinations. In incremental mode either cross-output target must
  preserve both sites in order. The proof supplies resolved symbols. The [native
  test](../crates/bald/tests/pe/arm64_branches.rs) decodes the emitted branch
  and its thunk (bb6c12a072).
* [X51](../crates/bald-wasm-load-order/src/load_order/proofs.rs) follows a Wasm
  reference and two definitions with arbitrary signature classes through variant
  selection. A direct call can remain undefined after two weak definitions.
  Check the first trigger in both offer orders, including an ordinary undefined
  competitor. Three lazy members exercise nested extraction. A child revisits
  both names of the suspended caller in either order. The proof projects nested
  parses onto references and checks the stack and extraction order. Native tests
  also process definitions and resume the caller (e124118346).
* [X52](../crates/bald-pdb-dbi/src/proofs.rs) checks every 16-bit
  module stream index through the admission rule used by the public
  constructor and the production field writer (44a4dcba35). In a
  64-byte DBI record a visible stream must preserve its index, symbol
  size and C13 size. Absent and stripped streams must have the nil
  index and zero sizes. The native test enumerates the public constructor
  separately, including the diagnostic path for 65535.

## From bounded examples to arbitrary prefixes

X48–X52 still exercise concrete combinations of stages. X53–X62 ask
which results hold independently of the number of preceding items.
Kani checks the empty state and the effect of one arbitrary step on
a state satisfying the invariant, or checks an arbitrary item whose
result is independent of the others. Applying those results repeatedly
uses the iteration and collection semantics described below. Kani
does not unwind the entire linker over an unbounded input.

* [X53–X54, ELF rescue](../crates/bald-elf-replace-imports-kept/src/rescue/induction.rs).
  The initial worklist contains only the requested section. Each pending
  caller has a path back to it. Given a real reverse edge, the next caller
  either has an intact parent chain or goes onto the stack with its exact
  object and section. A duplicate consumes no visit. A fresh pair consumes
  one of the 256 visits or stops the search when none remain. Kani checks
  the top entries, including a duplicate above a fresh caller, with two
  representative keys, arbitrary owner and section numbers and any
  remaining budget. Push and pop leave the lower stack untouched. This
  argument assumes accurate edges, chain verdicts and first-visit answers.
  The proof distinguishes an empty worklist from an exhausted budget.
  A failed lookup or exhausted budget leaves the decision incomplete and
  prevents re-placement. A native cyclic walk reaches a root at visit 256
  and reports an incomplete search at 257. Executable tests also exercise
  a renamed archive member and a caller beyond the visit limit.
* [X55–X56, RISC-V relaxation](../crates/bald-layout-relax/tests/proofs/lib.rs).
  The empty log deletes nothing. After any valid prefix, deleted bytes
  equal consumed bytes minus surviving bytes. Only the latest shortened
  call since alignment is eligible for restoration. Appending a four-byte
  deletion or shortening a call by four or six bytes preserves both facts.
  Alignment restores the eligible call only when necessary and permitted,
  rejects insufficient space, and on success returns the exact trim and
  reestablishes the invariant with no eligible call. The proof assumes
  ordered disjoint cuts within 32-bit offsets, an addressable end, and a
  marked run shorter than its power-of-two boundary up to 2³². It takes
  the log length, previous end and removed width from the log contract.
  A native run checks the vector across 16,385 consecutive alignments.
* [X57–X58, ARM64 branch pruning](../crates/bald-pe-range-thunks/tests/kani/induction.rs).
  Start with the per-site thunk allowance and extra space. Each output
  preserves the checked span and the executable count capped at 255.
  The independent calculation uses 128-bit arithmetic. Two or more code
  outputs with tail reserves disable the finite bound. Any unreachable
  aligned local branch then witnesses the initial search, survives
  filtering and defeats the final all-reachable check, regardless of
  other sites. The same implication holds for ordinary layouts given
  that the span bounds the distance before applying the addend. This
  uses the semantics of `any`, `retain` and `all` with matching resolved
  destinations. It assumes decoded inputs and valid placements. A native
  test checks two, 256 and 257 executable outputs with and without tails.
* [X59–X60, Wasm extraction](../crates/bald-wasm-load-order/src/load_order/proofs.rs).
  Project the replay onto one provider. Before its unique offer, the
  member remembers whether any strong reference arrived. During the
  offer it has extracted exactly when some name in the prefix needed it.
  Only the first such name triggers extraction. Later references and
  forced roots cannot extract it twice, even if parsing changed demand.
  This assumes correct provider and signature lookups. X51 follows
  three signature events into extraction. X62 generalizes the signature
  transition that supplies demand. The native replay exercises
  257 providers and a final offer of 258 names.
* [X61, PDB module headers](../crates/bald-pdb-dbi/src/proofs.rs).
  Starting with no modules, each iteration appends a fresh 64-byte
  header, names and padding. The header builder has no access to prior
  records. Kani checks an arbitrary byte against the full or stripped
  wire format, including contribution bytes, reserved zeros and stream
  fields. It checks rejection of source counts above 65535 in full mode.
  X52 checks raw index admission separately. Preservation of earlier
  records follows from append semantics. The native test compares full
  and stripped module tables with up to 1,024 modules and varying names.
* [X62, Wasm signature histories](../verification/aeneas/VariantHistory.lean).
  A valid table has unique signature classes, a primary entry when
  nonempty, and an uncalled undefined entry only in a singleton table.
  Lean checks the extracted search, edit and demand query for any valid
  prefix with room for one more row. Starting from the default table,
  each sequence of events that fits `usize` gives the same demand after
  every event, primary entry and ordered rows as a list specification.
  A distinct direct call must be remembered. A weak definition restores
  demand exactly when the old primary was defined and the matched class
  was strongly undefined. A strong definition clears demand. The
  transition preserves the table invariant and every old entry other
  than the new primary. A native test checks lookup and application of
  the edits on a vector with 258 classes.

### Section boundaries and mapped headers

* [X83](../verification/aeneas/WasmLength.lean) checks the ULEB value
  and next cursor for arbitrary input and offset, including truncated
  and overflowing lengths. [X84](../verification/aeneas/WasmCustom.lean)
  compares the borrowed bytes and absolute next offset for any image
  and section bounds. A following section cannot supply the terminator
  or the name. Native [tests](../crates/bald-wasm-room/src/tests.rs)
  check the pointer including an empty name.
  [X85](../verification/aeneas/WasmNameRange.lean) characterizes the
  accepted range for every u64 declared size. Section discovery
  precedes these checks.
* X86–X87
  start with one selected file-backed member. X86 selects either of two
  GNU LOADs. The other AT expression can be independent or absent.
  It covers all FILEHDR and PHDRS combinations for
  i386 and x86-64, with arbitrary power-of-two alignment and a representable
  first congruent position. It checks the LMA, file offset, extent and
  header rewind, including insufficient virtual space and a wrapped header
  prefix. X87 covers a FILEHDR segment whose virtual base was already
  lowered, including a later LOAD with its own AT. The gap must be
  charged once, with an error if the initial
  cursor exceeds 64 bits. Neither harness chooses the LOAD's members,
  reconstructs a NOBITS-only segment or serializes a program header.

### Branch rewriting and synthetic frame relocations

* X88, now the [Got32Forms](../verification/aeneas/Got32Forms.lean) proof,
  independently decodes the instruction at any offset of a section of any
  size, for arbitrary relocation kinds and addends. It checks the GOT32X decision
  and the kind, offset and addend retained after rewriting.
  [X89](../crates/bald-output-apply-i386/src/site/proofs.rs) follows a
  complete GNU call or jump through the actual direct and slot writers.
  It decodes the instruction after a symbolic 32-bit load bias, checks
  both call padding policies and preserves the neighboring bytes.
  It assumes an allocated, locally bound non-IFUNC site with a non-SIB
  base, the resolved movement flag and an assigned slot for indirect
  branches. The proof checks the address of that slot, excluding its
  contents and the dynamic loader.
* X90–X91, now the [FramePair](../verification/aeneas/FramePair.lean) proof,
  compare the section count after splitting and the one-based ordinal
  with the 24-bit field limit for all machine-sized inputs. For any number
  of sorted disjoint atom ranges, a frame site and a resolved
  target, it checks the selected section, pair order, address, width
  and flag bits of both relocation records for x86-64 and ARM64. Atom
  splitting and frame parsing precede the checks.

### DWARF version 4 frame records

* [X92](../crates/bald-eh-frame-read/src/proofs.rs) checks every prefix of a
  20-byte version 4 `zR` CIE after record framing. Both layout bytes are
  arbitrary. The proof checks GNU acceptance, the exact FDE encoding, the LLD
  rejection policy and the error category on short inputs. The alignment factors
  use one byte each and the return register uses one or two bytes. A companion
  harness with a v4 input checks the ordinary and replacement readers on nine
  arbitrary continuation bytes and any final byte of a signed data alignment
  factor. Only 0 and 0x7f may terminate it.
* [X93](../crates/bald-eh-frame-rewrite/src/cie_proofs.rs) checks the rewriter
  on complete 20-byte `zR` records for versions 1, 3 and 4, both byte orders, 4-
  and 8-byte words and every encoding byte. It checks whether conversion
  applies, the augmentation mode, the absence of insertions, the signedness and
  width, the new encoding, every other byte and the offset mapping. The same
  field bounds apply, with a single byte for the v1 register. A substitute for
  the CFI scanner checks the start of the NOP suffix and returns no relocation
  sites. Diagnostics and insertion of a missing R fail the proof if reached. A
  separate little-endian ELF64 case checks conversion after any valid ten-byte
  signed data alignment factor.

### Wasm memory and ARM unwind layout

* [X95](../verification/aeneas/WasmPlace.lean) checks every u64 data
  end and stack size, both ordering and PIC flags, alignment errors and
  overflow against natural arithmetic. [X96](../verification/aeneas/WasmHeap.lean)
  follows successful placement through the heap address limit. It models
  either source of the alignment request and only needs the definition
  lookup when no reference requested alignment. Data extent, options and
  membership are inputs. Page selection follows these checks.
* [X97](../crates/bald-arm-exidx/src/proofs.rs) checks the merge decision and
  successor state from an empty prefix or any prior description, varying the new
  32-bit word, external reference and merge flag. The writer check starts with
  three sorted code boundaries and an end marker after tie resolution. It
  computes which rows must survive, assigns spare rows in address order and
  decodes every output position from the ARM exception index writer. It checks
  the function address, descriptor, terminal row and bytes after the reservation
  for both byte orders, GNU and LLD policies, merging on or off and every
  sufficient reservation up to four rows. Each target must fit the signed 31-bit
  displacement from every slot. The proof includes inline descriptions and
  CANTUNWIND, excluding external unwind records, relocation tracking and range
  collection.

### SFrame input selection and placement

* X98, now the [SframeInputs](../verification/aeneas/SframeInputs.lean) proof, and
  [X99](../crates/bald-layout-bin-sframe/src/proofs.rs) follow section
  identifiers from the placement table into SFrame planning and back to the
  original file. X98 checks the exact ordered list for any number of placements,
  any 32-bit file and section index, all representable output targets, all special
  placement states and 64-bit section sizes. Only the headers of sections mapped to
  the output are read. X99 collects two sections
  from each of two files, assumes planning succeeds and checks every resulting
  placement and offset. The proof models the parallel collector by concatenating
  the two iterators. It excludes scheduling, parsing and the contents of the
  merged table.

### Mach-O string offsets and PE function padding

* [X101](../crates/bald-macho-linkedit/src/proofs.rs) computes the
  end of nine independently sized streams (0–16 bytes each) and checks
  the first eight-byte boundary at or above both that end and a 32-bit
  reservation. It checks all ten output ranges and slice identities,
  the optional signature's offset and size, and the final file and
  segment sizes. The start, caller-written string length and reservation
  span their full types. Signing uses the fallback name `a.out`.
  The shared payload size conversion is also checked for every `usize`,
  including the first length above 32 bits. The proof substitutes
  diagnostic formatting and backtrace handling.
* [X102](../crates/bald-args-pe-values/src/padding_proofs.rs) checks missing and
  empty values, up to ten decimal or leading-zero octal bytes, and either hex
  prefix with zero to nine suffix bytes. Arbitrary ASCII covers invalid digits
  and overflow. Check the exact value or the original error argument and
  unchanged slot. [X103](../crates/bald-pe-driver-lld-options/src/proofs.rs)
  starts from every setting and 16-bit machine code. Check rejection or
  the selected count and the effect on one decoded object. The proof
  equates the production CodeView reader to a single-record accessor
  for an optional compile record with arbitrary flags. A companion uses
  this accessor on two independently marked objects, varying explicit
  32-bit counts, prior padding, hotpatch compatibility and the native
  x64 override. A native test parses three COFF objects. The Kani
  proofs exclude outer COFF parsing and code layout.

### Further historical replays

* [X106](../crates/bald-atomic-write/src/proofs.rs) varies write, exchange and rename outcomes
  through the publication routine and the real temporary path guard. A single-name
  model observes unlinks and the Windows attribute update that a call to `keep` can
  perform. Failed writes and renames must clean up once. A successful exchange leaves
  the old destination to clean up. A successful rename (including fallback)
  transfers ownership and ends access to the source name.

* [X107](../crates/bald-special-output/src/proofs.rs) checks the real redirect
  destructor and later cleanup in a single-name filesystem model. Redirection,
  linker mode, input protection, path tracking, unlink failure and reuse during
  rollback can vary. The proof checks file presence and exact unlink attempts.
  Path lookup and rollback are modeled by their effects.

* [X108](../crates/bald-wasm-object/tests/kani/imports.rs) checks one compact or
  wide relocation in non-PIC GOT function discovery. For arbitrary relocation kinds
  and indices valid in the respective table, the proof observes both the argument to
  the symbol resolver and the result passed to import selection. The resolver may
  redirect to an arbitrary symbol.

* [X109](../crates/bald-layout-builtin-step/src/proofs.rs) starts with an eligible
  lazy GOT, a nonempty header of whole words and two supplied power-of-two page
  sizes from eight bytes through 2^63, with the protection page no larger than the
  LOAD page. It solves for the minimum file padding using the low address bits,
  checks address and offset overflow separately and follows the header through
  ordinary section placement. It checks both final cursors, LOAD congruence and the
  boundary of the writable slots.

* X110 runs `checked` with one
  regular predecessor and an absent working name. Acceptance requires the
  recorded identity and a matching digest. It checks both file names and the
  subsequent rollback on either side of the copy limit. An inode change after
  the digest check must prevent restoration and leave the new occupant alone.
  The sequential Linux model assumes arbitrary metadata with a size of at least
  four, successful guard acquisition and a collision-free digest over four
  variable bytes.

* X111 uses the same model after
  a large output moves, with a captured change time. It varies the file type,
  identity, time, contents and occupancy of both names. It checks that an
  unrelated rollback cannot act, then checks the owner's `Rollback::put_back`
  result and both final names. An unchanged file can return only to a free
  destination. A second move on another pair of names must be refused without
  disturbing either pair or disarming the original rollback.

* X112 starts with supplied
  alignment maxima for initialized and zeroed TLS, each any power of two
  representable in 64 bits. It checks placement under both GNU and LLD rules,
  optional template replacement and encoding after `refresh_tls`. A lookup model
  varies section presence and order. A symbolic probe checks the alignment and
  preservation of unrelated bytes across two candidate headers and a bystander.
  All three 64-byte headers have independent contents. Computing the maxima from
  input sections is outside this proof.

* [X113](../crates/bald-macho-commands/src/proofs.rs) decodes 32-bit ARM and
  64-bit ARM records emitted by `write_segment_with_sects` for initialized and
  zerofill sections in reverse order. Vary the virtual base and file offset
  independently. For representable extents and private tails, check segment
  spans, addresses, offsets and visible sizes. Only diagnostics are stubbed.

* [X114](../crates/bald-pe-driver-load/src/proofs.rs) merges two decoded definitions
  under GNU defaults, each with one read or write SECTIONS directive and an
  independently chosen positional or `/DEF:` origin. The section names may match or
  differ. With other metadata empty and space for both decoded entries, the proof
  checks the length, section name and flag of each directive after appending
  the merged result and then an empty definition.

* X115, now the [FinalSections](../verification/aeneas/FinalSections.lean) and
  [SectionNumbers](../verification/aeneas/SectionNumbers.lean) proofs, checks
  header numbering for arbitrary section counts. At 65,535 sections the absolute
  SECTION sentinel wraps to zero. Any number of unsplit SECTION fields pass through
  the deferred rewrite filter and `finish_absolute_sections`, with any disjoint
  ranges in any order. Each field ends with the final number and no other byte
  changes. This excludes scheduling and allocation of the image.

* [X116](../crates/bald-pe-driver-inputs/src/proofs.rs) routes one `-u` with or
  without a preceding distinct optional request through `driver_optional_includes`
  in both modes, with no globs. Stand-ins supply one decoded archive or COFF
  entry and an exact library name set. The match map stores one key and
  its result index. A second distinct key fails an assertion. The optional
  name is `x`. The input and `-u` names are symbolic single bytes.
  The COFF entry has an arbitrary storage class and signed
  eight-bit section number. The proof checks that GNU object roots depend
  on the definition, that both modes keep library matches and that the
  returned flag identifies plain objects. A separate example checks that
  the names-only wrapper preserves a plain object's name.

* [X117](../crates/bald-lto-index/tests/kani/index.rs) checks `Plan::take` and
  `Plan::indexed` on host and worker paths, including the parsed list path, the
  retained list operand and selection of regular bitcode, discarded empty output
  or saved stages. The proof varies saved stages and two module kinds independently.
  It stubs path display and the bitstream classifier and assumes an ordinary process.
  LLVMgold writes the list and output files outside this model.

* [X118](../crates/bald-lto-assembly/src/combined/proofs.rs) checks the production
  assembly staging loop in `combined::emit` with an ordered pair of distinct regular
  LLVM task IDs from zero through ten. It checks the task passed to the staging
  path callback, the bytes written in memory and the source and destination pairs.
  A native test compares all eleven target names in the stub with `temporary_path`.

* [X119](../crates/bald-wasm-load-order/src/load_order/proofs.rs) checks all
  permutations of two or three objects with two winning definitions on the path
  without rebinding. With arbitrary ordered symbol indices, references and
  discarded copies, it maps each new owner back to the original and checks
  names, symbol indices and an empty slot. A Kani stub preallocates two move
  entries and checks every push fits.

* [X120](../verification/aeneas/WidthChoice.lean) checks the extracted
  `MemberWidth` scan used by `Lazy::read`. An unspecified target always
  accepts. Otherwise the selected width must match the first memory flags
  or the presence of an enabled `memory64` feature. Lean covers both import
  paths, definitions, feature lists and unchanged state through linking
  metadata. The [old cases](../verification/aeneas/WidthFixture.lean) allow
  arbitrary limit bytes. Section framing and symbol parsing have
  [native tests](../crates/bald-wasm-archive/tests/width.rs).

* [X121](../crates/bald-args-parse-a/tests/kani/symbols.rs) checks operand
  routing after distinguishing short and long symbol options in GNU, Gold and
  LLD modes. A one-byte path models a non-file, regular file or archive.
  Filesystem probes are stubbed and there is no chroot. It varies the presence
  of a prior operand and checks positions, preserved arguments and the auxiliary
  hash through a second explicit symbols input.

* [X122](../crates/bald-script-dot-offset/src/proofs.rs) checks `eval_assignment` on
  the lowered ASSERT tree over a symbol in its own section, for every 64-bit section
  base and counter. It checks the offset classification and preserves the counter
  and section. It rejects every nonzero multiplier in the ASSERT recognizer. The
  proof supplies successful expression evaluation, traps an
  unexpected `eval_dot` and specializes recursive traversal to this tree with the
  production binary rules and no competing script definitions.

* [X123](../crates/bald-macho-incr-tables/tests/kani/unwind.rs) checks publication
  after placement for 74, 76 or 84 supplied bytes in a 76-byte reservation, varying
  the prior advertised size from zero through capacity. A two-segment image has
  decoys and single-byte names. A successful overlay model checks write offsets and
  lengths and observes the visible size and an arbitrary byte of the reservation.
  The probed payload byte varies independently of the value shared by the
  remaining bytes, exposing misplaced bytes as well as incorrect padding.
  Oversize output must be rejected before writing. Encoding the payload is outside
  the proof.

* [X124](../crates/bald-relink-args/src/proofs.rs) checks the normalization used
  by `hash_with_natvis`, then the resulting key, recorded path and either
  candidate note from `noted`. A prior unrelated digest can put the match
  second. For one option spelling it varies temporary status, direct input
  treatment, readability and a byte of content. The Unix model unrolls the
  seven-byte prefix comparison, classifies the path, models reads, observes the
  hash call, represents the formatted key and compares single-component names.

* [X125](../crates/bald-link-lto/tests/kani/dso.rs) checks
  `forget_hidden_dso_references` with two names, either or both of which can
  have only shared-library references. It varies both ELF visibilities, probe
  status, whether the second claim mentions the defined name and native
  references independently for both names. It uses real IR claims with a
  two-slot set model for membership and removal.

## Linux x86-64 validator

[X133–X136](../crates/bald-validate-got/src/fields.rs) also run with
`scripts/check-validators-aeneas.sh /path/to/aeneas`. The
[decoder proof](../verification/aeneas/FieldDecode.lean) compares the
extracted decoder and field width against the forward ABI expression
over mathematical integers, reduced modulo 2⁶⁴ before checking the
required sign or zero extension. It covers PC32/PLT32, PC64, absolute
32/32S/64 and TLS TPOFF32/64 and DTPOFF32/64. It assumes a resolved
target. [Byte round trips](../verification/aeneas/FieldObserved.lean)
recover the original arbitrary payloads and the destination relative
to the next instruction for a direct call with addend −4.
[Partition by induction](../verification/aeneas/FieldSpans.lean) runs
the extracted span calculation on any list of offsets and widths.
Success means every byte belongs to exactly one relocation or untouched
run. The two-field result includes adjacent fields and empty tails.
The full caller, instruction parser and symbol resolution remain outside
these proofs.

[X137](../verification/aeneas/BucketSysv.lean) and
[X138](../verification/aeneas/BucketHeader.lean) run in the same suite.
They translate the complete [lookup validator](../crates/bald-validate-elf/src/hash.rs).
Each proof starts with one bucket, fixed header fields and the symbol names
`a` and `c`. The three u32 words for the head and links vary independently.
SysV accepts exactly the two orders that visit both rows once and stop
at zero. GNU additionally varies every bit of the 64-bit bloom word.
The low probes at bits 6 and 8 and their shared probe at bit 24 are all
required. Both chain words must match, with the terminal bit set only
on the second. The [two edits](../scripts/validator-aeneas-mutations.tsv)
admit a missing SysV row or an incomplete GNU probe pair.
[Native tests](../crates/bald-validate-elf/tests/hash.rs) exercise more
than one bucket, a later first row and the order of name lookups.

## Historical linker decisions across formats

* [X139](../verification/aeneas/SpanTemplate.lean) now proves the template
  reservation used by the ELF planner with independent remaining intervals for
  RELRO and ordinary data and a power-of-two alignment. It checks that RELRO
  takes priority when both are present, the unused cursor stays unchanged and
  failure preserves both cursors. It also checks maximal aligned placement
  and the one-byte minimum even for zero-only TLS. A subsequent ordinary
  reservation must fit below the template or leave the cursor unchanged. Only the
  full-segment diagnostic is stubbed. The [allocation checker](link-allocation.md)
  runs the original front-allocation fault and a second edit that picks data
  when it should use RELRO. Both must change the two observed cursors and
  invalidate the proof of the selected segment or its new boundary.

* [X140](../crates/bald-layout-bin-attrs/tests/kani/stack.rs) checks stack
  selection after an empty property merge, with or without input notes. It
  varies the full 64-bit request and both linker modes on little- and big-endian
  AArch64, i386 and x86-64. It checks record count and decodes the property
  type, payload width and value from the encoded output. A second check starts
  with any prior stack maximum and a memory seal. The new stack value must
  preserve the maximum under the selected policy and leave the seal intact and
  in order.

* [X141](../crates/bald-cache-path-policy/src/proofs.rs) checks
  `CachePaths::check_base` and `is_cache_magic` against a stable file with arbitrary
  length, eight header bytes, file type and independent open, stat and read
  outcomes. It checks read attempts and overwrite permission, including failed reads
  that leave bytes in the buffer.

* [X142](../crates/bald-input-cache-store/tests/kani/release.rs) runs
  `settle_output_before_release`, `output_identity` and the in-place refresh
  branch for an existing cache. It varies capture failure, early release,
  identities before and after release and refresh success, modeling stat,
  sealing and header writes. Another identity read after a change must reuse the
  result of the first retry.

* [X143](../crates/bald-elf-replace-again/src/proofs.rs) checks whether a full
  link can reserve the same transaction slot after `ProvisionalImage` stages an
  edit and runs `write_and_publish`. It varies staging, write, image and ledger
  publication outcomes, assumes successful discard and runs the spawned task
  eagerly. A counter distinguishes an early publication attempt from a slot that
  remained empty. Success returns the staged revision when saved and the
  unpublished marker when optional state could not be saved.

* [X144](../crates/bald-native-argv/src/proofs.rs) classifies native option words of
  up to twelve arbitrary bytes, including UTF-8 spellings and empty input. A
  symbolic answer models driver recognition. It checks classification, whether
  recognition runs at all and the exact borrowed directory span for non-Mach-O
  joined `-L`.

* [X145](../verification/aeneas/WasmPublish.lean) follows a successful
  `DataExtent::for_image` through publication and `reserve_aligned` for
  every size and alignment power. The proof checks exact fit, overflow,
  unchanged state on refusal and the published limit for either policy.
  Export of newly reached archive members remains outside the proof.

* [X146](../crates/bald-pe-relink-artifact/tests/kani/drift.rs) checks
  `Proof::read` on up to two drifted PE side outputs with the lookup order
  reversed. It computes the image's timestamp change and checks retained bytes
  or the PDB association. The model supplies arbitrary stat fields, a content
  word and symbolic GUID and age observations, including missing observations.

* [X147](../crates/bald-elf-replace-relink/tests/kani/outcome.rs) exercises the
  production outcome handling in `bald_elf_replace_relink::run` on a symbolic
  placement result and zero to four cached warning tags after an optional
  previous diagnostic. A recording sink and clock check the result and exact
  sequence, including duplicates, with no replay on refusal.

* X148 follows
  `Module::direct`, `Module::descriptor` and `Source::reopen` with arbitrary
  two-byte original, on-disk, repaired and rewritten contents. The Unix model
  assumes successful file I/O and staging, a possible mapped file and a
  generation that changes on rewrite. A different equal-length slice must stage
  its own bytes even at the same generation.

* [X149](../crates/bald-wasm-load-order/src/load_order/proofs.rs) checks two nested
  strong references through `Replay::reference` and `extract`. It varies both
  trigger indices, the permutation of name IDs and whether a file already completed.
  It checks COMDAT parse starts, member identities and both suspension records
  used by signature ordering.
  The model supplies the two input cursors, checks preallocated vector capacity and
  fixes the unused hash seed. Downstream variant sorting and discarded-symbol
  binding remain outside this check.

* [X150](../crates/bald-layout-script-state/tests/kani/discarded.rs) checks the GNU
  `LayoutEnv::defined` decision and `ObjSym::value` for both command-line orders and
  self-default queries. Both symbols read as zero. The discarded input remains
  defined after the script. The proof supplies an opening observation and
  single-entry lookups. A current body write must override a negative observation. It
  excludes input resolution and PROVIDE selection.

* [X151](../crates/bald-macho-unwind/src/proofs.rs) runs the external UNSIGNED
  resolver's `symbol_offset` and `UnwindEntry::with_end` for one defined symbol or
  import, an optional placement, arbitrary 64-bit addresses, little-endian addend
  and image base, 32-bit length and encoding and optional LSDA. Widened arithmetic
  checks offset eligibility, function row and zero-encoding boundary for
  representable pairs.

* [X152](../crates/bald-pe-incr-pdb/src/proofs.rs) runs `alias_edits` and
  `AliasEdits::apply` with one alias, one ledger entry, two patched objects and
  a possible outside caller. Duplicate references must produce exactly one
  addition. Both objects share the storage class and section number. The decoded
  ledger, reference lists, symbols and sets use one-key models with nonzero
  one-byte names.

* [X153](../crates/bald-pe-incr-pdb/src/proofs.rs) follows `alias_edits` through
  `AliasEdits::apply` and the driver's `alias_publics` construction. It models
  one decoded alias, one patched object, independent prior use from inside and
  outside the patch, one-byte names, one-key sets and one resolved output with
  arbitrary offset, section number and provider key.

* [X154](../crates/bald-layout-assign-records/tests/kani/spelling.rs) feeds
  `symtab_record_unless` into the production `localize_script_records` loop for
  one global or weak symbol, in fast and general storage. The serial model uses
  a scalar byte search and symbolic script decisions for literal and stripped
  names, without inherited nodes or a hidden-local override. The proof checks
  the final binding for `f@V` and `f@@V` in GNU and LLD modes, including the
  spelling override.

* X155 runs the bounded proof
  reader and Unix diagnostic fallback. Modeled I/O covers failed open, metadata
  and read operations and growth beyond 1 MiB after the size check. For a
  decoded record only the PDB change time matters. Vary metadata, link counts,
  optional PDB and statistics settings. Check the diagnostic and paths queried.
  A native test uses real proof reads and a hard-linked PDB.

* [X156](../crates/bald-subprocess/src/worker_proofs.rs) follows the
  `WorkerLaunch` selection through `InheritedCallerHandle::close` for an
  arbitrary witness. The model supplies zero to two distinct inheritable handles
  after parent filtering and deduplication, assumes lossless numeric transport
  and records close calls without running Windows. A worker handle may reuse a
  numeric value from the caller.

* [X157](../crates/bald-pe-incr/tests/kani/servers.rs) runs the PE object-change
  gate and `unchanged_modules` on up to two changed servers. An unrelated server
  can precede or follow the linked one. A reader supplies one mapped server, a
  one-byte GUID and one saved type record. Zero to three new bytes represent
  missing data, truncation, replacement or growth.

* X158, now the [DebugMapSizes](../verification/aeneas/DebugMapSizes.lean) proof,
  checks `FunctionStabs::forward`, used in `forward_debug_map`, on any sequence of
  named functions and anonymous sizes from either suppression state.
  Translation failure ends the stream. It varies addresses, descriptors, lengths
  and independent folding and translation outcomes through callbacks. The proof
  checks emitted records, name interning, suppression of orphan sizes and
  resumption.

* [X159–X160](../crates/bald-output-patch/tests/kani/pages.rs) check
  `relro_off_shared_page` with two disjoint preceding sections of arbitrary
  type, representable ends and any power-of-two page. The proof checks the first
  protected byte against the last occupied byte, both range ends and exclusion
  of TLS zero-fill. For up to two preceding ordered nonoverlapping LOADs on 4
  KiB pages with a congruent, representable file mapping, `empty_load_offset`
  must preserve the last applicable file mapping, including across a fileless
  gap.

* [X161](../crates/bald-version-script/tests/kani/memo.rs) calls
  `classify_global` as a writer before `with_default_version`, then as a reader
  and writer after insertion. A second two-row table can reuse the same index
  without changing the first table’s classification. Each table covers either
  named node, hidden symbols and unmatched globals. Single-threaded models
  provide zeroed slots, unique node ownership, front insertion, exact-index
  shifts and pattern results. The production methods perform the cache lookup,
  code conversion, invalidation and updates.

* [X162–X163](../crates/bald-output-apply-riscv64/tests/kani/low.rs) check RISC-V
  low relocations after section-symbol validation with one indexed high and symbolic
  labels, addends, values and GOT classification. LLD uses the label unchanged. GNU
  requires the signed low displacement to agree with the existing high. Both proofs
  check missing pairs and decode I and S fields on arbitrary instruction words,
  preserving unrelated bits.

* [X164](../crates/bald-gc-state/src/frame_proofs.rs) checks frame pruning,
  debug ownership and sweep order for a frame (plain or suffixed), code, debug
  info and a separately live `.eh_frame_hdr`. Vary prior discard flags,
  collectability and both frame policies. A stub discards selected debug
  candidates assuming no incoming references.

* [X165](../crates/bald-elf-link-options/tests/kani/lazy_target.rs) checks the lazy
  scan, ELF identity and target inference through link option construction with no
  extracted objects or explicit target. Modelled archive units supply RISC-V headers
  with symbolic class, byte order and file type. A later x86-64 relocatable must
  leave the first RISC-V target intact.

* [X166](../crates/bald-pe-extract-scan/src/providers/proofs.rs) checks PE
  provider precedence, retry and the GNU extraction guard across two independent
  archive positions or a two-slot rescan group with a symbolic prior import
  definition. In a group, two 16-bit reference times determine which member is
  next. There is at most one member per name with arbitrary offsets, including a
  shared member. The auto-import directory has one entry and there are no
  additional providers.

* [X167](../crates/bald-elf-replace-resolve/tests/kani/placement.rs) checks the
  refusal and lazy escape cache against widened range arithmetic for one decoded
  section and one original range, with an optional earlier `.bald.data`
  extension of any size. A second named query must still see a nonempty
  extension. Placement, flags, liveness, zero filling, addresses and sizes vary.
  The shared library observation is supplied as an optional name.

* [X168](../crates/bald-elf-replace-copies/src/election.rs) checks three
  definitions of one ELF name with distinct symbolic link ranks, arbitrary
  provider selection, at most one strong definition and an optional prior owner.
  Single-slot collections expose the elected index for comparison with an
  independent priority minimum. Missing ranks must reject ambiguous weak
  elections before publication.

* [X169](../crates/bald-input-libsearch/src/proofs.rs) checks the selected
  input, probe order, count, search flag and direct fallback against the first
  acceptable candidate. Modelled paths and filesystem responses cover local and
  direct names and every split of up to four explicit and default directories
  through the production iterator, with symbolic presence and optional four-byte
  identities. Both GNU path concatenation and LLD path joining map to the
  candidate ID for that directory. This checks search order independently
  of path spelling.

* X170 checks
  recording and reclaiming local function slots across two units with arbitrary
  body indices, either insertion order and up to three definitions of the first
  key. Once ambiguous, it must stay ambiguous without disturbing the other key.
  A two-entry model replaces hash storage. Production code chooses the keys and
  handles ambiguity. A native test uses hashbrown.

## Historical replays beyond 80

* [X184](../crates/bald-elf-replace-reach/src/rescue.rs) checks reachability and
  every memo entry on a chain of three single-section files reached from a fourth
  file. The first file can change, and each section can acquire a new root
  independently. The leaf query starts with an empty memo or reuses the result
  of an earlier query on the middle section. Parent and owner indexes are projected.
  The production walk must propagate rescue to descendants while leaving lost
  ancestors unreachable.

* [X185](../crates/bald-relink-lazy-layout/src/shape/proofs.rs) checks the
  production copy plan on one admitted 32-byte section with one CREL table. The
  section view, fingerprint and decoder are projected. A three-slot buffer uses a
  comparison and swap for the two windows. Two arbitrary decoded offsets and kinds
  cover all supported widths, no-ops, overlaps and invalid fields. A symbolic byte
  probe checks exact gap coverage, and every copy must be ordered, in range and
  translated to the correct output address. Implicit addends must be refused.
  One companion checks the admitted ranges and CREL directory of a
  four-section ELF64 object. Another models those disjoint slices at
  fixed offsets and runs the production decoder on two explicit records
  in five bytes. It applies the gap writes, checking an arbitrary byte
  and both guards. It retains the bounded sort and substitutes the
  fingerprint and error representation. It uses two preallocated rows
  with the production full decoder. A native test connects the
  stages on a Clang object with 125 relocation pairs.

* [X186](../crates/bald-reproduce/tests/kani/cache.rs) checks response filtering and
  borrowed operands of a five- or six-word ELF invocation. Both forms of the cache
  option must be omitted and both surrounding groups retained. The separate value
  and neighbors vary independently over six strings including whitespace, switches
  and the delimiter. A native invocation drops a separate cache option and keeps
  all literal paths after `--`, including a filename spelled `--cache=x`. Quoting
  and path relocation occur later.

* [X187](../crates/bald-reproduce/tests/kani/layout.rs) checks the command suffix,
  response groups and effective last-wins layout for two or three standalone
  switches or input names. The native and Wasm writers share the suffix. Independent original
  and replay defaults model environment and debug probe results, including the
  chroot case.

* [X188](../crates/bald-pdb-globals/tests/kani/aliases.rs) checks a patch
  definition with a preceding unrelated edit and two sorted PSI records under
  arbitrary section numbers, offsets and flags. The production search, name scan
  and publication code distinguish stale coordinates and co-located names.
  Bounded storage and valid records with one-byte names replace the hash table
  and validating readers.

* [X189](../crates/bald-pe-manifest-merge/src/proofs.rs) checks recursive
  element equality, namesake lookup and attribute conflicts on two parsed
  assembly trees. Each has one trustInfo chain and a symbolic execution level.
  The assembly namespaces vary independently across v1, v2 and v3. A foreign
  namespace on the second trustInfo must append regardless of execution level.
  For assembly namespaces, equal levels must merge to one chain and different
  levels must fail. The model compresses two singleton wrappers after checking
  their policy and uses bounded slots. XML parsing, serialization and SDK
  handling are outside the proof.

* [X190](../crates/bald-elf-replace-state/tests/kani/replay.rs) checks when a
  validated record loads after a nonempty archive replay. One or two groups have
  symbolic counts including zero. A representable update can affect both. An
  abandoned attempt must leave the session reusable. The accepted retry must
  commit the exact counts and preserve source identity, flags and aliases.
  Bounded storage and sequential initialization model the record and cache. File
  I/O, grouping and owner admission are inputs.

* [X191](../crates/bald-macho-link-synthetics/tests/kani/bounds.rs) checks that
  both bounds of parsed Mach-O `__DATA,__const` resolve to the correct addresses
  with a decoy sharing either name on either side of the matching output, with
  no append. Constant-data defaults and overrides, explicit section and segment
  renames and representable address ranges vary. Production routing, binding and
  resolution use one-entry rename maps, borrowed names, real section extents and
  a fixed output pair with append counting. The harness checks the standalone
  segment lookup for both a matching and an unrelated segment. Matching raw names spuriously
  creates an empty section.

* [X192](../crates/bald-pe-incr-place/tests/kani/private_code.rs) checks two COFF
  contributions sharing one namespace across two recording shards, with a symbolic
  discard, code and COMDAT flags and either merge order. The production group
  recorder and patch placement dispatch must offer every surviving private code span
  to suffix ordering, with the exact owner, output, offset and end. Projected COFF
  headers and a single-key map feed the actual policy. A recording sink
  checks the request. The companion `published_code_respects_both_markers`
  takes private code with no registry reflow through production placement.
  It checks the spans and bounds of four runs in output 1 around the gap
  `[8, 24)`, including unchanged state on refusal. It uses fixed keys and
  actual span vectors as in X193.

* [X193](../crates/bald-pe-incr-suffix-order/src/final_placement.rs) checks
  final placement and subsequent eligibility on four runs with one active owner.
  The run starts empty or with an arbitrary valid interval summarizing accepted
  placements. Success extends it by minimum start and maximum end. Refusal
  preserves it. This step repeats while the neighbors and owner stay fixed. A
  growing PE contribution must fit between both retained endpoints. The proof
  checks each owner's span, the new bounds or empty run and eligibility for the
  next suffix. Keys are fixed across two namespaces, offsets are symbolic and
  diagnostic rendering is stubbed.

* [X194](../crates/bald-pe-implib/tests/kani/descriptor.rs) checks GNU import
  library assembly on i386, AMD64 and ARM64. Two libraries supply disjoint
  descriptor and thunk names as tagged symbolic keys. At the COFF serialization
  boundary the proof checks an arbitrary byte of the terminator, zero bytes,
  widths, alignment and absence of relocations in both null thunk slots, the
  sole external and advertised symbols. Every pair of members must have disjoint
  definitions, even when both members are unreferenced.

* X195 checks the
  GNU section sort and the resulting LOAD boundary for a retained empty NOBITS
  and nonempty PROGBITS at the same address for any representable power-of-two
  page size. Script order, write and execute permissions, separate-code policy
  and representable file size vary. The empty member must precede the loaded
  bytes and share their LOAD exactly when the address lies inside a page. At the
  page boundary the LOADs split. Header emission and retention are outside the
  proof.

* [X196](../crates/bald-wasm-types/src/partial.rs) checks partial-link flags,
  table pinning and final layout with a competing explicit table. A discarded or
  relocated call can precede a live implicit call. Both indices, definition
  order and preserved flags must agree with decoded call operands, relocations,
  discard decisions and prior no-strip flags. The fixture uses array-backed
  storage for funcref tables. It omits the instruction and symbol codecs and PIC
  writes.

* [X197](../crates/bald-elf-replace-debug/src/rewrite/range_proofs.rs) checks
  ELF debug retirement, range emptying and resolution for a decoded object with
  one or two adjacent 64-byte DWARF32 address-range records and two local code
  symbols. An unchanged object with a revived section must retire every record,
  preserve both headers when present and clear all stale tuples without touching
  later storage. The resolver must supply both the retained and newly placed
  addresses with independent symbol offsets. A one-entry section map models
  prior placement. File writes and field encoding are outside the proof.

* [X198](../crates/bald-elf-replace-inputs/src/live/archive.rs) checks caller
  liveness, scan count and disk reads across a two-member archive with symbolic
  membership, selection and call flags. Either member can change. The production
  member predicate tests recording and the skipped address in a shared mapping.
  The model supplies the replaced address, decoded calls and section liveness.
  Paths and names use single-entry sets. Reads can fail.

## Revisiting the final five entries

* X209 checks all
  64-bit script page sizes. Admission must preserve a nonzero power of two or return
  the original invalid value for the diagnostic. For two ordered file bytes with
  equal permissions, GNU demand-paged LOAD splitting must agree with an independent
  page-index calculation. The mutation treats an invalid size as one byte. The
  original parent already rejected it.

* [X210](../crates/bald-elf-map/src/output/proofs.rs) checks map output for final
  and relocatable ELF links under GNU and LLD. Path presence, print requests,
  cross-reference-only output and independent file and stdout results vary. The
  proof compares the render mode, byte sequence, sink order and tagged error. A file
  error must stop stdout. Real filesystem writes, transaction commit and diagnostic
  formatting are outside the model. The mutation restores the superseded nonfatal
  GNU branch.

* [X211](../crates/bald-macho-incr-image/tests/kani/overlay.rs) loads and edits the
  final body page before the Mach-O link-edit handoff. With two mapped four-byte
  pages, all nonempty body extents and all valid edit positions vary. Only
  page-aligned limits may widen. An accepted handoff must retain the modified byte,
  its neighbors, the file length and the page index. The mutation permits promotion
  of a partial resident page. The historical scheduler failure is replayed
  separately.

* [X212](../crates/bald-macho-core/tests/kani/patch_headers.rs) checks current
  [Mach-O placement](../crates/bald-macho-incr-live/src/extent.rs), repair
  dispatch and the emitted section size for a matched
  custom section. The allocation and both atom cursors span the full field
  widths. For an ordinary array, an oversized cursor must fail. Otherwise
  the allocation stays fixed and any required repair writes the cursor in
  little-endian order at the header's size field. A nonempty `-sectcreate`
  section has no atom bytes and no reserve. It must reject added atoms and
  retain its full visible size even if another header needs repair.
  The proof supplies exact-array classification, fixed alignment and one
  output slot. Losing the private tail exposes reserve bytes. This checks the live
  path independently of the deleted plan cache.

* [X213](../crates/bald-args-parse-pe/src/exclusions.rs) checks the PE exclusion
  rule on every Unicode scalar and compares the real split iterator against an
  independent byte scanner on every ASCII operand of up to five bytes under both
  drivers. The complete ordered sequence of offsets and lengths checks up to
  three fields, including duplicates, empty fields and embedded colons. A native
  test exercises joined and separate options, Unicode names, list selection,
  appending and operand consumption. Restoring GNU delimiters for LLD changes
  the resulting names.

## Production fault replay

The [composition catalog](../scripts/kani-compositions.tsv) assigns
one edit and a minimum number of explicit witnesses to each of the 213
harnesses. The [bounded proof review](kani-bounded-review.md) describes
additional edits that revealed gaps in the historical proofs.

The sort equivalence proof now feeds two even addresses to the production
ELF64 encoder and checks the reordered sites, first word and encoded
length. Its two new witnesses cover a descending pair with an unaligned
base and a duplicate pair. The table retains its original measurements.

Use `python3 scripts/kani-mutations.py --exact X07 X12` to replay the
encoder and publication faults, or omit selectors to include both
catalogs. The clean harness must reach every cover and meet its recorded
minimum. A mutant must fail at the stated assertion in the named proof
file. A build failure, exhausted unwind bound or incomplete solver
result cannot satisfy that requirement. The selector follows both the
production source and proof crate on changes.

The ordinary Kani runner reads the same witness counts. It checks each
harness separately in parallel output, rejects incomplete solver reports
and fails if loop discovery loses a harness. The
[native replay](../scripts/check-composition-faults.py) also runs 22
production changes across the original twelve packages and three validator
changes that skip checking a target, a copied run or the suffix. These cases
exercise full inputs, real files or larger bounds. The replay builds
an isolated archive of HEAD, checks each clean baseline and requires
the intended assertion or validator diagnostic. The Kani workflow
runs it on schedule and on dispatch with mutations enabled.

## Reproducing the checks

For the [last five entries in the original sample](kani-regression-audit.md),
the current-code probes have 31 named coverage goals. The two Mach-O
replays, deleted on 2026-12-19 with the other include-based proofs, also
needed the original Git history. They checked ten more goals on the fixed
commits and expected assertion failures on their parents.

```sh
python3 scripts/kani-mutations.py --exact X209 X210 X211 X212 X213
```

X184–X198 cover 15 more distinct fixes from the [same sample](kani-regression-audit.md).
The clean harnesses require 82 coverage goals. Each fault replay must
fail the named assertion. From a committed revision with Kani 0.68.0, run

```sh
python3 scripts/kani-mutations.py --exact X184 X185 X186 X187 X188 X189 X190 X191
python3 scripts/kani-mutations.py --exact X192 X193 X194 X195 X196 X197 X198
```

X139–X170 address 30 distinct fixes in the [original sample](kani-regression-audit.md).
The page-mapping and RISC-V relocation fixes each have two proofs.
The current catalog retains four Kani checks in this range. Run
the [WebAssembly proofs](aeneas.md#webassembly-sections-and-memory-layout)
to replay X145 along with X83–X85, X95–X96 and WAS6.

```sh
scripts/check-wasm-aeneas.sh /path/to/aeneas
scripts/check-spans-aeneas.sh /path/to/aeneas
python3 scripts/kani-mutations.py --exact X144 X151
```

X106–X125 each cover one historical decision. The nine remaining Kani
harnesses require 47 named witnesses. Run X120 through Aeneas and the rest with
Kani 0.68.0 from a committed revision.

```sh
python3 scripts/kani-mutations.py --exact X106 X107 X109 X113 X114
python3 scripts/kani-mutations.py --exact X118 X122 X124
scripts/check-wasm-width-aeneas.sh /path/to/aeneas
```

For X97–X99 and X101–X103, run

```sh
python3 scripts/kani.py --parallel bald-arm-exidx bald-layout-bin-sframe bald-macho-linkedit bald-args-pe-values bald-pe-driver-lld-options
python3 scripts/kani-mutations.py --exact X97 X99 X101 X102 X103
```

For X88–X93, run

```sh
python3 scripts/kani.py --parallel bald-output-apply-i386 bald-eh-frame-read bald-eh-frame-rewrite
python3 scripts/kani-mutations.py --exact X89 X92 X93
python3 scripts/check-crates-aeneas.py --format macho /path/to/aeneas macho-eh-prune
```

For X48–X62, run the Kani and Lean checks, replay the faults and
exercise the native paths with

```sh
python3 scripts/kani.py --parallel bald-elf-replace-imports-kept
python3 scripts/kani-mutations.py --exact X48 X53 X54
scripts/check-wasm-symbols-aeneas.sh /path/to/aeneas
cargo test --locked -p bald-elf-replace-imports-kept -p bald-layout-relax -p bald-pe-range-thunks -p bald-wasm-load-order -p bald-wasm-signature-variants -p bald-pdb-dbi
cargo test --locked -p bald --test incremental_relinks --test riscv64 --test pe_arm64 --test wasm_links -- \
    elf_replace_gc_survivors alignment_padding_can_undo_one_call_relaxation \
    arm64_branches_across_incremental_tail_reserves_use_thunks arm64_random_branches_reach_their_targets \
    unfilled_signature_variants_still_extract_lazy_members --nocapture
```

The linker regressions ran on Linux x86-64 with GCC, Clang, LLVM tools,
Node and the pinned Rust toolchain's LLD. Check the test output for
skips if any of these tools are missing.

The writer landed in `7037658b15`, settlement in `19d214a42d` and the
next eight changes in `34cbadd0ae` through `9efe255d02`. The GC and PDB
proofs landed in `1451a80e4e`. The widened publication proof landed in
`55e215ab46`. The preview consumer accompanies this document.
The runs used isolated checkouts of the corresponding changes. They do
not represent a replay of every proof on a single revision.

These checks used Kani 0.68.0 and CBMC 6.11.0. Select a package from
the table or run the groups below. The runner enables stubbing, discovers
the GC loop bounds and keeps unwinding assertions enabled. GC and field
preview use MiniSAT with explicit arrays and SAT preprocessing disabled.
The preview uses about 2.1 GiB of solver memory with checked pushes.
The MSF round trip alone in this group disables automatic assertion
reachability traces. The default run exhausted the shared machine's memory while
processing those traces. The runner requires both explicit boundary
witnesses and a successful completion record for that proof.

```sh
scripts/check-relr-aeneas.sh /path/to/aeneas
cargo test --locked -p bald-elf-relr
python3 scripts/kani.py bald-output-dyn-relocs
python3 scripts/kani.py bald-elf-incr-endbr bald-output-patch
python3 scripts/kani.py bald-macho-patch-saved bald-elf-incr-endbr-scalar
cargo test --locked -p bald-macho-patch-saved --lib
python3 scripts/kani.py bald-elf-replace-imports-kept
cargo test --locked -p bald-gc-closure --test closure
python3 scripts/kani.py bald-dynamic bald-layout-veneer bald-pdb-msf
scripts/check-validators-aeneas.sh /path/to/aeneas
cargo test --locked -p bald-validate-history -p bald-validate-placement -p bald-validate-got -p bald-validate-elf
python3 scripts/check-composition-faults.py --check
python3 scripts/check-composition-faults.py
cargo test --locked -p bald-layout-dyn-info -p bald-dynamic --lib
cargo test --locked --no-default-features -p bald --test elf_dynamic_links --test elf_replace -- packed_dynamic_relocations::relr_ exhausted_relr_room
```

The native CLI cases need the repository's x86-64 ELF test tools.
The capacity test also needs a working host C compiler. Run the package
tests for any row with `cargo test --locked -p PACKAGE`. Use the same
base as the proposed change to check CI selection.

```sh
git diff --name-only --no-renames -z "$BASE" HEAD | python3 scripts/kani-changes.py --matrix --base "$BASE"
python3 scripts/check-kani-roadmap.py
python3 scripts/kani-mutations.py --check
```

### Measurement notes

Times below are rounded Kani verification seconds on a shared four-core
machine with 16 GiB RAM. They exclude builds and vary with concurrent
jobs. This table preserves the first 21 measurements. The later
five GC proofs took 249, 102, 160, 44 and 183 seconds and reached
17 goals. The two field preview proofs took 607 and 758 seconds and
reached eight goals. Solver time includes contention with other jobs.

| Package | Harnesses | Covers reached | Verification seconds by harness |
| --- | ---: | ---: | --- |
| bald-output-dyn-relocs | 2 | 6/6 | 210, 225 |
| bald-reloc | 1 | 3/3 | 20 |
| bald-layout-settle | 2 | 5/5 | 3, 169 |
| bald-elf-replace-relr | 4 | 8/8 | 4, 40, 123, 376 |
| bald-elf-incr-endbr | 1 | 7/7 | 1,007 |
| bald-output-patch | 1 | 4/4 | 194 |
| bald-gc-mark | 3 | 9/9 | 124, 141, 150 |
| bald-elf-replace-imports-kept | 1 | 4/4 | 66 |
| bald-dynamic | 1 | 3/3 | 410 |
| bald-layout-veneer | 1 | 3/3 | 112 |
| bald-pdb-msf | 2 | 3/3 | 16, 46 |
