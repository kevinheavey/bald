# RELR loader equivalence across edits

> **Deleted (2026-12-19):** the Kani harnesses in `bald-elf-relr`'s
> `window` modules and in `bald-elf-replace-relr` (X06–X09, X65–X67,
> X71–X74, X81, X100, X104–X105, X126–X127), and X63 and X75 in
> `bald-reloc`, were removed to keep those crates under the 1,000-line
> limit. The sections that describe them are historical.

For any load bias, the model of a loader reading the last published RELR
table produces the same word at **every address** as an independent model
that never sees a table. The loader visits each live site once and every
other site zero times. Counting visits matters even when the bias is zero.

[From RELR edits to mapped ELF bytes](relr-files.md) extends this result
to ordered writes, parallel chunk scheduling, address translation and
fresh dynamic-tag lookup. It also proves a separate certificate checker
for actual linked files with mixed relative relocations.
[The combined theorem](relr-pipeline.md) carries those checks through
repeated edits using programs derived from Rust MIR.

[Eager binding across shared objects](relr-dynamic.md) checks a separate
x86-64 subset with imported data and functions. It proves exactly which
relocated words can change when the provider order changes.

[Versioned binding](dyn-group.md) derives the search order from
a captured namespace and dependencies, checks GNU and SysV lookup and
verifies required versions and relocation effects for each reachable
shared object. Separate proofs cover [assignment](dyn-layout.md),
[emission](dyn-writer.md) and [incremental updates](dyn-incremental.md).

[Dynamic runtime coverage](dyn-runtime.md) describes the lazy, TLS,
indirect function, copy, initialization and cross-target proofs and tests.
[Mixed graph loading](dyn-runtime-graph.md) connects emitted records to
shared memory, callbacks and concurrent publication.
[Mixed relocation across 21 ELF targets](dyn-parity.md) and
[unified process histories](dyn-unified.md) describe cross-target
execution and the x86-64 interleaving theorem respectively.

## Predicting decisions from requests alone

[Relr.Decisions.history_loader](../verification/RelrDecisions.lean)
quantifies over any finite sequence of placements, images without a
table and incremental edit requests. The predictor keeps logical sites,
padding, tag presence and a function from addresses to application words.
It counts canonical words to decide capacity, checks cursor limits on
those words and uses the last eligible record to determine each addend.
It never consumes a physical outcome or reads back a physical table.

`checkpoint` proves that starting from any valid logical plan and its
rendered image, the two executions agree on **every decision** and the
entire final state. This includes tag presence, exact bytes and application
memory. A valid plan may contain duplicates, be out of order, or have so
much padding that an incremental read will fail. `checkpoint_loader`
then proves the visit and value claims at every address. The theorem
applies to every prefix, including a failed edit followed by a successful
one. The logical and physical models share eligibility rules, requests,
mapping predicates and the decision about whether other layout sizes fit.

### When two histories produce different loaded words

[Relr.Order.aligned_run](../verification/RelrOrder.lean) compares two
histories of arbitrary length starting with the same publication bytes
and tag presence, even if the table is malformed. Corresponding commands
have the same kind, removals, mappings and size constraints. Placements
must supply the same set of sites and patches the same set of packed
targets. Their order, multiplicities, addends and initial application
words may all differ. Under these conditions every decision and the
final published table agree. This covers any permutation of a patch's
records and applies to every prefix.

For two such histories starting without a table, `distinguish` proves
that one logical forecast suffices for both. At any address, for any
common bias, the loaded words differ exactly when the reference values
differ modulo the target width. The last committed matching record
wins until a full replacement resets application memory. A rejected
patch can never mask a difference. This comparison concerns the RELR
stage and excludes the effects of residual relocations.

### From machine arithmetic to publication

[RelrScan.lean](../verification/RelrScan.lean) models paired attempts
with an accumulated OR mask. The production-style scan subtracts two
64-bit bit vectors and rotates the difference right by two or three.
`rotateIndex_eq` decomposes the rotation into a quotient and residue.
The sorted suffix stays within one window behind the mathematical
cursor, so wrapping cannot turn a site below it into an accepted slot.
`machineEncode_eq` proves **exact word equality** with the canonical
codec, including duplicate runs, partial pairs and cursor wrap. Sorting
in this model uses Lean's merge sort.

[RelrRefinement.lean](../verification/RelrRefinement.lean) uses that scan
on duplicate-bearing inputs. `history_exact` proves equality to the
canonical execution from any starting state, even a malformed table.
`incremental_bound` proves that a successful checked read can only return
sites that fit the machine encoder. The proof handles arbitrary byte
lists and does not assume a prior successful encoding.

* `atomic` proves an exact extent and byte bounds on publication. All
  other outcomes leave the previous physical state intact. `discard`
  shows that deleting one failed attempt preserves all later outcomes.
* `retry_fits` proves a placement's byte hint suffices when other sizes
  fit and the address set stays the same. Input order, multiplicities
  and application words can all change.
* `patch_commits_iff` gives the exact ELF64 little-endian acceptance
  conditions in the model. The prior table must exist and be readable,
  packed sites must fit and map, and the new encoded extent must fit.
  With no table and no new eligible records, the result is unchanged.

## Underlying codec and committed edits

[Relr.History.wire_history_loader](../verification/RelrHistory.lean)
quantifies over ELF32 and ELF64, both byte orders, arbitrary initial word
values, and finite lists of sites, edits and records of **any length**.
There is no bound on the number of bitmap windows, duplicate entries,
gaps, changes of alignment residue, retries or spare words.

* The physical side sorts and removes duplicates, packs a table, and
  serializes it. Each successful edit reads the preceding bytes, drops
  obsolete sites, adds eligible records, writes their implicit addends
  in encounter order, and publishes another byte stream. An empty set
  produces an empty stream. A refused attempt preserves the publication.
* The reference side tracks a membership predicate and one value per
  address. A surviving site stays live. A new eligible record revives its
  address even if the edit removed that address. The last eligible addend
  wins. The reference answers each query by looking for the last matching
  record independently of physical write order, sorting or packing.
* The loader interprets literal addresses and individual bitmap bits,
  adding the bias modulo the target word size on each visit. The proof
  establishes equality by induction on edits, using a separate induction
  for the records within each edit. Every prefix is itself a history.

[RelrCodec.lean](../verification/RelrCodec.lean) proves that a nonempty
bitmap consumes at least one site, so input length always suffices for
the recursion. The encoded word count never exceeds the site count.
Given any fitting reservation, `settled` proves the padded output has
exactly the reserved byte length, every byte is below 256, and decoding
recovers the sites in order. It covers literal resets, runs of consecutive
bitmaps and any number of trailing empty bitmap words.

The incremental reader is stricter than the loader. For ELF64 little
endian, `incrementalSpec` characterizes acceptance for arbitrary input
bytes. The length must be a multiple of eight, a bitmap must follow a
literal, and the exclusive end of every literal or bitmap must fit in
64 bits. A literal at the last even address fails the cursor check. Even
a padding word advances the cursor by 504 bytes. On success both readers
agree. `checked_history_loader` applies this rule at each read and compares
the published result to the reference over just the committed edits.
A failed read leaves the prior image intact up to the point of fallback.

## Where the Rust implementation enters

[Aeneas](relr-rust-encode.md) extracts both production encoders, settlement
and writer, the byte swap and the ELF64 reader. ELF1, ELF2, ELF8, X01, X02,
X04, X05, X10, X11, X68, X76, X77–X80, X129–X132 and X178–X182 use the
[RELR mutation catalog](../scripts/relr-aeneas-mutations.tsv). The
[Kani catalog](../scripts/kani-compositions.tsv) lists the remaining
symbolic checks and their minimum cover counts. The table includes
[historical cases](kani-compositions.md) that no longer have a Kani harness.

| Proof | Rust boundary and assumptions |
| --- | --- |
| [ELF1 and ELF2](../verification/aeneas/RelrLoader.lean) | Arbitrary even addresses that fit the target. Ordinary ELF32 and ELF64 and authenticated ELF64 decode to the sorted distinct input. The [ELF64 shape proofs](../verification/aeneas/RelrShape.lean) also check exact direct and bitmap words. |
| [ELF8](../verification/aeneas/RelrAuthRetry.lean) | Two decisions around a reservation with the same required byte count. Checks exact settlement, shrinkage and sticky fallback for every packed count and any successfully allocated section ID. |
| [X01–X02](../verification/aeneas/RelrPairs.lean) | Both ELF widths, two even in-width addresses, exact borrowed reservation, optional padding, full output bytes and ordered loader visits. |
| [X10](../verification/aeneas/RelrAuthPlan.lean) | The AUTH partition shrinks to a single GOT site. Even after the original addend returns, all three records remain in RELA. |
| [X11](../verification/aeneas/RelrAuthJoined.lean) | The GOT moves across passes of equal reserved size. The extracted planner and writer agree on record counts, unique addresses and final bytes in both byte orders. |
| [X04–X05](../verification/aeneas/RelrSettlement.lean) | Retry with independent old and new ELF64 bitmap slots. A subsequent empty table stays present, while a removed section has no words. |
| [X63](../crates/bald-relr-collect/src/packing.rs) | Given a resolved base-relative site, the collector and dynamic writer agree on packed, ordinary, unaligned and typed fields across 21 architecture variants. Varies GNU and LLD modes, tags, relocation number, alignment, optional caps of 1, 2 or 4, and one deletion with representable coordinates. The oracle uses ABI numbers. Building a prefix of many deletions is outside this proof. |
| [X64](../crates/bald-layout-placement/tests/kani/legacy.rs) | Reversing any whole-word legacy array twice restores every byte offset and preserves its residue for four- and eight-byte words. |
| X65–X67 | A literal consumes its duplicate run one step at a time. Inserting a sorted site sets exactly its slot, and flushing a nonempty mask emits precisely the pending bits and advances. Varies the prior mask, observed bit and cursor, including wraparound at the address limit, checked against a wider mathematical cursor. |
| [X68](../verification/aeneas/RelrSettlement.lean) | Every supported architecture, any initial hint and space, and the entire current vector up to the allocation limit. Readiness is equivalent to having enough whole slots and all other tables fitting. An absent section preserves the prior hint. |
| [X69–X70](../verification/aeneas/RelrFile.lean) | Refuse invalid, short or ragged reservations before writing. At any valid index the emitted word is the current entry or padding value one, with the correct byte range. The later target byte swap is separate. |
| X71–X74 | One checked cursor transition, one iteration over remaining bits, and per-record retention, routing, file mapping and fallback. With no table, X74 checks one step given the prefix's packability. It also scans two independent records and checks refusal or preservation of both records in order. |
| [X75](../crates/bald-relr-collect/src/packing.rs) | Given GOT lookup, binding and resolver facts, an eligible address slot survives collection for arbitrary signed addends and representable slot addresses. A native test exercises the actual lookup. |
| [X76–X77](../verification/aeneas/RelrEndian.lean) | Both widths and byte orders, exact published bytes with padding, loader visits, all biases and [checked ELF64 reads](../verification/aeneas/RelrCursor.lean). |
| [X78–X79](../verification/aeneas/RelrStreamHistory.lean) | Composition across placement attempts, successful and refused edits, and the final loader value at any address. |
| [X80](../verification/aeneas/RelrRanks.lean) | Adjacent exchanges preserve both partition points. The extracted sort constructor preserves the ranks and they classify every position, including duplicate runs. |
| X81 | At an arbitrary position, paired and suspended scans agree on the stopping index and pending bits. The literal scan consumes precisely the equal prefix in the same two-site segment. |
| X82 | Across arbitrary output prefixes, a watched byte receives the correct payload or filler exactly once inside the reservation and no stores outside it. |
| X94 | The production loop fills every checked slot in order. The word at an arbitrary position matches the isolated stream operation and reads back as payload or padding in both byte orders. |
| X100 | For both widths, the encoder emits the exact sequence of literal and bitmap words specified by completed scans. Each loop makes progress and the encoder consumes all sites. Scan results and vector storage are symbolic. |
| X104 | At any position the literal scan reports EOF or consumes exactly the equal prefix, preserves the next site and initializes an empty window. |
| X105 | The paired scan consumes the longest encodable prefix, marks exactly its slots and leaves the first refused site pending. The flush emits a word exactly when the prefix is nonempty. |
| X126–X127 | For either width, all four production encoder loops preserve exact loader membership at any address. Inputs are sorted, even, in-width sites. The loader observes pushes directly. |
| X128 | Connect a selected wire word to its cursor, visit, biased value and checked incremental read, including arbitrary padding. |
| [X178–X182](../verification/aeneas/RelrLoadMap.lean) | From little-endian headers to the first matching file offset, exact file span, BSS exclusion and disjoint ranges. [Dynamic destinations](../verification/aeneas/RelrDestinations.lean) preserve the first record even with duplicate keys. |
| [X129–X132](../verification/aeneas/RelrRowHistory.lean) | Check a RELA row from bytes through routing, then the effect of an adjacent exchange, a common suffix and publication on the loaded value. |

Full links and incremental rewrites borrow the same `SortedSites` view.
The encoder consumes duplicate literals and sets repeated bitmap bits
idempotently. A rewrite therefore needs no separate sort or deduplication
before encoding. A literal establishes an `EvenAddress`. Advancing
by whole words preserves parity, and `Bitmap<WORD>` uses the same width
for insertion and flushing. These types leave the sorted-input and
target-width assumptions of the induction proofs explicit.

A [layout generation](../crates/bald-layout-settle/src/generation.rs)
borrows the producing layout exclusively until the reservation decision.
The other size checks get a shared view. Finishing consumes the generation
and either drops its words or installs them in the borrowed layout. The
writer still checks the actual section and output bounds before storing.

An [incremental edit](../crates/bald-elf-replace-relr/src/edit.rs) keeps
the original dynamic tag locations. Each incoming RELA record either
stays unpacked, supplies a mapped addend and site together, or rejects the
edit. Only a completed plan that fits the reserved area can queue the table
and its two tags. A mapping or size error truncates the byte queue to its
entry length, preserving other pending work. This is the RELR contribution
to a patch. The outer writer remains responsible for file publication.

The Rust encoder rotates the byte distance right by two bits for ELF32
and three for ELF64. An aligned distance becomes a slot index. Any
misalignment sets a high bit, so a single comparison against 31 or 63
rejects both gaps and changes of alignment. X65 and X67 check the first
candidate after a literal or a bitmap against a 128-bit cursor even when
the stored cursor wraps. X66 checks the slot update independently.

### From unsorted sites to the published value

[X78 and X79](../verification/aeneas/RelrStreamHistory.lean) now run
on the Aeneas translations. The [old Kani loop contracts and
history harnesses](https://github.com/kevinheavey/bald/blob/eb515c7af38707294c5ff28a0648e749f3437766/clanker-docs/relr-proof.md#loop-contracts-in-rust)
used a watched slot and symbolic storage. The Lean proof carries the
published bytes, the value at a chosen address and the layout hint as
separate observations. The reference state in
[RelrPublished](../verification/RelrPublished.lean) records the value and
a single membership bit. It never reads an encoded word to decide
whether a site should be present.

* A [placement](../verification/aeneas/RelrFullAttempt.lean) can update
  the hint even when it has to retry. Publishing requires enough slots,
  the other sections to fit, an integral number of words and the whole
  section to fit the output. Success reads the actual padded section
  in target byte order. A refusal retains the previous application
  value and table.
* A [patch](../verification/aeneas/RelrPatchAttempt.lean) receives a
  matching little-endian ELF64 snapshot. Its dynamic tags must identify
  the prior table. If checked cursor arithmetic rejects that table,
  the old publication survives. Otherwise the forecast removes old
  sites, adds eligible rows and tests mapping and capacity. The last
  eligible row for the watched address supplies its addend. An accepted
  edit reads the table and field back from the saved bytes.
* Induction compares the whole sequence of decisions and hints. At exit
  the selected bytes decode to a strictly increasing list. The loader
  visits the chosen address exactly once if the reference says it is
  live and never otherwise. The loaded value agrees for every bias
  modulo the target width.

X129–X132 use [Lean over the extracted Rust](relr-rust-decode.md).
The little-endian reader and routing proof covers partial and unaligned
rows. After an arbitrary edit history, exchanging adjacent rows of
the next request preserves the input ranks, mapping status and packed
table. The loaded word changes exactly when the edit publishes, both
rows write different addends to that word and no later row overwrites
it. The difference survives a common load bias modulo 2⁶⁴.
This compares the table and application bytes in the saved snapshot.
It assumes disjoint writes to distinct application words and separation
from the table and tags. The result gives no permission to reorder
residual RELA records.

**Remaining boundary.** The general argument uses the standard library
contract that sorting yields a nondecreasing permutation. Lean checks
the rank argument for arbitrary input lengths. The sorting implementation
remains trusted. The caller supplies each placement and the next ELF
snapshot. Matching that snapshot to the prior publication is an explicit
hypothesis. The [file proof](relr-files.md) handles the scheduling of
replacement writes. Parallel byte swapping and operating system publication
remain outside the proof. Native tests exercise concrete combinations of
these stages.

The machine model checks even, in-width placement addresses and
representability of new packed addresses. An eligible incremental record is relative, has symbol
index zero and is even-addressed. Application words are independent, so
overlapping fields at distinct addresses are outside the claim. The
caller supplies removals, mapping, available space and the fit of
unrelated sections. The decision theorem predicts acceptance from
these inputs. The history theorem stops before applying residual
RELA records. The file checker covers symbol-free relative RELA.
The conditional retry bound leaves convergence of the entire layout loop,
correctness of symbol resolution, a refinement of all Rust control flow
to Lean and correctness of the operating system loader open.

## Executable checks

[RelrCheck.lean](../verification/RelrCheck.lean) rejects unexpected axioms
in the theorem dependencies. [The Rust generator](../verification/relr_cases.rs)
runs the real encoder on 1,908 inputs and serializes the result by shifts.
Lean checks exact bytes and recovered sites in both byte orders. Cases
include every bitmap slot, all triples from a boundary set, long
duplicate runs and shuffled streams near both address limits.

[RelrTrace.lean](../verification/RelrTrace.lean) replays 174
[production attempts](../crates/bald-output-dyn-relocs/tests/relr_trace.rs)
across four width and byte-order histories. The physical model and
logical predictor advance independently from requests. At each step
the check compares status, hint or published extent, tag presence,
bytes and field observations. The trace includes 2,873 checks of
implicit addends, visit counts and values at a bias of −256. It uses
the real settlement, section writer, byte swap and ELF64 rewrite.
Incremental steps wrap the previous table in a fixture and apply the
ordered field writes to the trace's memory.

[Native publication tests](../crates/bald-output-dyn-relocs/tests/relr_publication.rs)
also carry the actual file bytes across 24 rewrites, alternating the
table destination. They compare tags, guard bytes, queued writes,
residual records and loader effects at four biases with a fresh map.
They exercise mapping and capacity failures and malformed prior tables.

A separate test runs all 720 orders of six packed records targeting
three sites. Every order produces the same two RELR words, but there
are eight distinct file images. One common write reduces this to four.
Overwriting both other sites leaves a single identical file. Every
step also attempts an unmapped write and a one-byte-short reservation
before publishing. These executable checks sample the correspondence
between Rust and Lean.

[The long-table test](../crates/bald-output-dyn-relocs/tests/relr.rs)
writes 65,538 data words and enough padding to reach three words beyond
1 MiB at each width. It checks every little-endian output word, runs the
parallel byte swap and compares every big-endian word, including the last
partial chunk. Guard bytes on both sides must survive.

[The x86-64 Linux history](../crates/bald/tests/incremental_relinks/relr_history.rs)
builds 13 states, each packed and unpacked, both incrementally and from
scratch. The 52 images include 23 successful replacements and one mandatory
fallback when packing is first needed without a table. It checks the dynamic
tags, relocation multiplicities and values of 2,063 words per image at
three simulated biases. With the system interpreter installed it also
executes each image and checks the pointers reported by the running program.

[Architecture regressions](../crates/bald/tests/elf_dynamic_links/packed_dynamic_relocations.rs)
check that GNU PowerPC64 keeps narrow typed fields out of RELR in both
byte orders, that clearing a four-byte field preserves its neighbor, and
that the AArch64 GOT slot for `x + 8` receives the same relocation and
addend with packing enabled or disabled.

## Reproduction

Use Lean 4.36.0, Rust and the [pinned Aeneas fork](relr-rust-encode.md).
The [Kani workflow](../.github/workflows/kani.yml) pins the Lean archive
by checksum. The history test requires an executable scratch filesystem
supporting incremental replacement. In an overlay workspace on Linux,
set `TMPDIR` to a suitable tmpfs.

```sh
scripts/check-relr-proof.sh
scripts/check-relr-aeneas.sh /path/to/aeneas
cargo test -p bald-elf-relr -p bald-layout-settle -p bald-layout-records
cargo test -p bald-output-dyn-relocs --test relr --test relr_publication
cargo test -p bald --test elf_dynamic_links --test incremental_relinks -- packed_dynamic_relocations relr_history
```

## Encoder performance

The inner loop tries two sites per iteration. Either can stop the scan
without consuming the pending address. X66 checks one insertion, and the
three-site loader proofs exercise both positions and a window transition.

To measure the encoder, build the [RELR benchmark](../crates/bald-elf-relr/benches/relr.rs)
with `cargo build --release -p bald-elf-relr --bench relr`. Run the resulting
binary with a case and iteration count, for example `4-dense 125`. Compare
`words` and `fingerprint` before comparing elapsed times. The measurement
includes input copying, sorting, encoding and output destruction.

On a Xeon Platinum 8573C with Rust 1.100.0 and release ThinLTO, 72 rounds
pinned to one CPU rotated all six orders of the original encoder
(`a364d1aefb`), the proof refactor (`a10169938d`) and the paired loop.
The earlier 12% dense ELF32 slowdown did not reproduce under these
conditions. Median paired times fell by about 15% on dense inputs of
both widths relative to the proof refactor. Duplicate and clustered
inputs took 13–14% less time. Shuffled inputs showed no clear change.
Sparse ELF32 took 14% less time. Sparse ELF64 was within noise, including
a separate 150-round run. These timings apply only to this microbenchmark.

For the typed encoder, the release benchmark's x86-64 `encode` disassembly
matched `70b90223bd` byte for byte, including loop placement. In 72
alternating paired rounds on the same CPU model and compiler, the median
time differences across ten cases were within ±2.4%. Every output word
count and fingerprint matched.

A separate ELF64 comparison timed just the rewrite's site preparation
and encoding. It used the same 65,536-site inputs and fresh copies, with
`sort_unstable` and `dedup` before `encode` in the baseline. Letting
`encode` do the single sort and absorb duplicates reduced median paired
time by 38% for dense and clustered sites, 16% for duplicates and 18% for
sparse sites. The shuffled case was noisy. This comparison excludes
address mapping, byte writes and the rest of the incremental link.

### Cursor and publication changes

Against `3ce64a2f13` on the same CPU model and compiler, the cursor and
nonempty payload types kept the instruction count of the release encoder.
The comparisons at the slot cutoffs used equivalent strict and inclusive
bounds. Across 72 paired rounds per case, every fingerprint matched and
the median time differences ranged from −2.41% to +1.91%.

For the ELF64 rewrite, dropping the site vector before queuing the tags
made repeated all-unpacked edits about twice as expensive in a standalone library
benchmark using the glibc allocator. The linker uses its own allocator.
Over 64 iterations the process made 196 `brk` calls instead of five.
Keeping the plan alive until publication restored the original count.
The focused benchmark parsed a dense 16,384-site image once, retained
one in four sites, and timed `rewrite` with no new records, one record,
or 16,384 dense, shuffled, mixed or unpacked records. In 100 paired
rounds, median changes ranged from −10.58% to −0.94%. This includes
destroying the write queue and excludes file I/O.

The end-to-end comparison used optimized x86-64 `bald-elf` binaries
(`ci-test`, no default features), one pinned CPU and 160 paired rounds
per case. Each PIE had 16,384 slots with dense, clustered, irregular,
sparse or two-byte-offset sites. Each incremental edit changed addends
and had to report a replacement link. All 1,600 paired ELF files were
identical. Median wall-time changes ranged from −3.30% to +0.09% for
full links and −3.78% to −0.25% for incremental links. The middle half
of each case's differences spanned zero. These runs cannot rule out
smaller costs or regressions on other machines.

### Sharing the production scans with Kani

Against `9692a9aa0b`, extracting the two scans preserved the optimized
x86-64 encoder object byte for byte under Rust 1.100.0. The release
ThinLTO benchmark also had an identical executable `.text` section and
matching word counts and fingerprints for all ten cases. These checks
apply to this compiler and target.

Sharing the two encoder loops for X100 also preserved the optimized
x86-64 object and the ThinLTO benchmark's executable `.text` section
byte for byte against `e407493883` with Rust 1.100.0. All ten word
counts and fingerprints matched.

For X104–X105, the optimized `encode` disassembly without LTO matched
`bb0b814942` byte for byte under Rust 1.100.0 on x86-64. In the release
ThinLTO benchmark the only changes inside `encode` were four address
displacements on the odd-address panic paths. All ten word counts and
fingerprints matched.

For X126–X132 the changes are confined to verification, tests and
their dependencies. Against `15dd3446d3`, Rust 1.100.0 on x86-64
produced a byte-identical optimized encoder object and ThinLTO benchmark
`.text` section. All ten word counts and fingerprints matched.

## Writer performance

Against `122ddb1192` with Rust 1.100.0 on x86-64, the optimized
`write_relr` function had identical instruction bytes with LTO disabled.
In the release ThinLTO `relr` integration test binary, both versions
occupied 427 bytes at the same address. The only byte changes were two
displacements for source locations on bounds-error paths. The loop and
the rest of the successful path matched byte for byte. These comparisons
hold for the tested compiler and target.
