# What a static ELF patch may leave untouched

A jump can preserve a call to a growing function. A caller that embedded
the function's size still needs a new value. The
[SIZE fix](https://github.com/kevinheavey/bald/commit/6bf93c865541c2be4ae321ad5db2966966f24015)
motivated a more general question. Given a valid previous generation,
which reads of the new generation can a selective repair safely skip?

## Main results

[LinkDemand.Elf.run_correct](../verification/LinkDemandSource.lean)
starts from two ordered lists of object files, the old ELF, its cache
header, the driver mode, the proposed placements and jumps, and the
planner's input records. The current ELF bytes are absent. If the
executable Lean checker returns an image, it proves all of the following.

* There is a successful full repair at that placement. Every byte of
  every live field agrees with it. This includes the ordinary copied
  bytes represented as literals, both SIZE widths and the opcode and
  displacement of each five-byte forwarder. Padding can differ.
* The SIZE cache bit still covers every current SIZE reader. The result
  can be used for the next checked edit.
* For each admissible cold placement of the same decoded job with
  disjoint live sections, a fresh image exists and satisfies
  [Equivalent](../verification/LinkDemandCompare.lean). Both images
  recover the winning input label's declared size after accounting for
  the addend. [total](../verification/LinkDemandCompare.lean) classifies
  every ordinary live site. Literal bytes agree with the input. Address
  uses in both layouts lead to the same winning definition in a live
  section. The patch may reach the body through a single E9 jump while
  the cold image points directly at it. Two uses of symbols
  strictly inside their live sections compare equal in one image iff
  they compare equal in the other. A one-past-the-end symbol could
  coincide with its neighbor in just one layout.

The same-placement result is stronger when the initial bytes also agree.
[LinkDemand.execute_eq](../verification/LinkDemandCertificate.lean)
proves equality of the optional images after certification, including
write refusals and the bytes outside the fields. The
[sparse writer](../verification/LinkDemandSparse.lean) runs the encoder
only on selected fields. A skipped field gets a file extent check, so a
shrink cannot leave part of it beyond EOF. Pairwise disjoint writes
protect all retained bytes.

## Why a skipped field is safe

1. [Reader discovery](../verification/LinkReaders.lean) constructs and
   sorts rows for the surviving tables, runs the shared index lookup,
   checks exact spellings and deduplicates by file. With coherent
   metadata the result has exactly the membership of a scan of all
   definitions and references, including losing definitions. Both the
   fingerprints and the index hash may collide arbitrarily.
   [spelling_eq](../verification/LinkDemandSource.lean) proves the
   base-257 key injective on byte strings.
2. At each successful adoption boundary, every reader of every
   accumulated name is whole. Files initially whole can be absent from
   the shelf. A later promotion still reaches every affected reader.
   A failed lookup or veto produces no accepted state.
3. [stable](../verification/LinkDemand.lean) uses the last publication
   rows and both movement checks. A name still outside the movable set
   retains its pin. When size tracking is on, the old size must also
   have been present and equal. A missing or ambiguous lookup cannot
   silently certify a pending size. [previous_iff](../verification/LinkDemandObjects.lean)
   proves that an answer requires exactly one matching eligible row.
4. [coverage](../verification/LinkDemand.lean) derives the existing
   [coversFields](../verification/LinkCoverage.lean) condition for
   ordinary fields, including the obligation to handle forced names.
   The extended [history proof](../verification/LinkDemandHistory.lean)
   instead derives membership of every omitted field in the previous
   image from the same reader argument, the original site and base,
   and the current symbol producers. It never appends missing objects
   to the planner's final set.
   [must_revisit](../verification/LinkDemandHistory.lean) makes the
   consequence explicit. A changed public address forces its readers
   into the whole set. A size change forces every SIZE reader into that
   set even when the address stays fixed.
5. [cold_history](../verification/LinkDemandObjects.lean) establishes
   the invariant from the decoded size records and the
   [serialized summary](../verification/LinkDemandCache.lean).
   [tracks_next](../verification/LinkDemandSize.lean) uses the first-use
   guard on rewritten sections and the predecessor invariant on other
   sections. A conservative true bit can outlive its last reader.
   [history](../verification/LinkDemandHistory.lean) then covers any
   finite number of commits, including changes to unrelated file bytes.

There is also a progress result. For any nonempty set of pending size
changes, [one_round](../verification/LinkDemandProgress.lean) derives
the exact resulting whole set when the rows remain stable on replanning,
there are no retirements or required-name vetoes, and reads and budgets
permit adoption. [commits_resize](../verification/LinkDemandCertificate.lean)
takes the input producer conditions and representable, nonoverlapping
fields and proves the patch actually succeeds in this case.

[Planner.loop](../verification/LinkDemandRetry.lean) also generates
the requests itself from a function that can return different definitions
at each adoption boundary. It handles SIZE and ordinary retirements.
`Planner.sound` proves safety for every successful result. For progress,
suppose at most three designated names together meet every nonempty
request, with each request allowed, readable and in budget. Every batch
must include a previously unseen designated name. So irrespective of
batch sizes, `Planner.terminates` proves the planner settles within
Bald's three-retry limit. If the terminal producers and the field
layout meet their contracts, `Planner.successful` proves the combined
planner and patch succeed.

## What carries over to the next edit

[refresh](../verification/LinkDemandRows.lean) tracks the ordinary
symbol table for one spelling at a time. The caller supplies the current
winning labels, their correct string offsets and a deterministic section
lookup. For each name, discard all its old rows or keep the whole group
when the size is unchanged and the previous lookup was sound. Dropping
just one of two conflicting entries can expose a stale singleton.

The model computes the eligible rows from the new definitions. The
assembled table can be any permutation of those rows and the retained
ones. Every positive lookup then returns the declared size of the
current implementation, even with a shorter exported jump. This gives
the lookup premise of [accounts](../verification/LinkDemandCertificate.lean)
for the next edit. `pending_change` forces a changed, unseen name
in the definition scan into the next resize list. The proof permits
duplicates and missing rows. The Rust table rewrite and byte writer
still have to satisfy the retention and assembly rules.

[Visibility.visible](../verification/LinkDemandVisibility.lean) composes
the selective repair histories with the [dispatch](link-pipeline.md) and
[rollback](link-transaction.md) models for a single installed file.
A fast commit needs a successful checked reconstruction using the visible
predecessor. A full expansion supplies a fresh reconstruction and a new
cache bit. Other writers may update headers, symbols and unused bytes
outside the live fields. No correctness condition applies to a rejected
candidate. Under the existing swap assumptions and successful cleanup,
a failed link that used a fresh inode leaves the previous file visible.
A failure that consumed the old inode withdraws the file. The newest
commit or withdrawal determines visibility after any finite sequence.
If a file remains, it has a fresh counterpart that agrees on all its
live bytes. The visible file can seed another edit after cache admission.

## What reaches Rust

The [Aeneas check](aeneas.md) freshly extracts the production code.

| Boundary | Checked connection |
| --- | --- |
| Lookup, pin publication and budgets | The existing [matching](link-closure-mir.md), [publication](link-prefilter.md) and [threshold](link-adoption.md) refinements supply the shared contracts. |
| Old symbol eligibility | [LinkDemandRefines](../verification/aeneas/LinkDemandRefines.lean) proves the translated function for arbitrary records. |
| Readers of a size, resized names and their readers | [ReadersOfSize](../verification/aeneas/ReadersOfSize.lean) proves the functions of `bald-size-readers`: the two relocation types, the names whose old size is missing or different, that a name with several old definitions has no size, and that all tables which spell a name are found, or none is answered if a candidate cannot be read. |
| Ordinary and exported symbol rows | [LinkDemandRowsRefines](../verification/aeneas/LinkDemandRowsRefines.lean) proves all fields of both rows from [Definition::rows](../crates/bald-elf-replace-symtab/src/definition.rs) for nonlocal, non-TLS symbols. This includes the checked addition and the error result on overflow. |
| SIZE32 and SIZE64 | [LinkRepairSize](../verification/aeneas/LinkRepairSize.lean) proves the translated relocation writer against the field contract, including refusal, short buffers and wraparound. The model for Rust's wrapping signed addition uses Aeneas unsigned wrapping addition and a cast. |
| Cache flag | [CacheHeadEncode](../verification/aeneas/CacheHeadEncode.lean) and [CacheHead](../verification/aeneas/CacheHead.lean) prove the byte that the flag has in the cache, in both directions. |
| Callers | The tests in `size_dependencies.rs` and `size_observers_folds_and_branch_graphs.rs`. That a size change asks for its readers before anything is written, that the first reader of a size needs a full link, and that the flag is set where a table has such a relocation are not proved. |

General Rust services such as maps, concurrency and I/O are outside the
proof. The two Lean versions use the same contract sources. The trust
boundary includes the compiler, Charon, Aeneas and the library models.

## Scope and assumptions

* The byte reader covers direct static little-endian x86-64 objects with
  ordinary default-visible names, file-backed PROGBITS, no archive
  extraction or section GC, and a fixed GNU or lld policy. It uses the
  existing six address kinds and adds SIZE32 and SIZE64. Unwind metadata
  and arbitrary program behavior, including observation of numeric
  addresses, are outside the result.
* [certify](../verification/LinkDemandCertificate.lean) checks the
  unedited contributions and bases, metadata coverage, association of
  live names with their owners, and the origin of each used symbol.
  A changed binding needs a matching publication row with the old pin,
  current placement, public address and declared size, or a promotion.
  A positive old lookup must agree with the previous input. For
  retained bindings it checks winner, base, forwarding record and
  size. These are checkable producer obligations. The proof does not
  establish that every Rust planning attempt satisfies them.
* The caller supplies layout proposals, the final definitions, the
  initial objects and either movement rounds or a replanning function.
  The checker reruns adoption and checks the final outstanding requests.
  The general certificate allows earlier requests from other sources,
  including promotions. Safety places no minimum-work requirement on
  them. Layout selection, validity of the OS mappings, cache admission
  and the effects of the installation and rollback syscalls have separate
  obligations. [Routes](../verification/LinkDemandSize.lean) checks
  virtual separation, a unique forwarder at each entry, an occupied
  destination and avoidance of direct targets.
* The checker verifies the old live bytes and the cache flag against the
  predecessor. A production link need not rescan its previous file this
  way. The inductive theorem reuses a proved predecessor. The proof
  describes the selective field writes, with other bytes left to their
  respective producers. It imposes no claim of whole-file identity
  between independent links.

## Reproduce

Run on x86-64 Linux with the toolchains in [aeneas.md](aeneas.md).

```sh
scripts/check-aeneas.sh /path/to/aeneas
scripts/check-relr-proof.sh
scripts/check-relr-proof.sh --images
```

The default standalone run [audits the theorem dependencies](../verification/LinkDemandAudit.lean)
against Lean's standard axioms. The image run also builds a
[private observer](../verification/link_demand.py) and compares all five
of its outputs per driver with uninstrumented Bald. For both GNU and lld
it records a cold generation and four grow/shrink edits with a call, an
address, two SIZE reads and an untouched object. The
[replay](../verification/LinkDemandReplay.lean) reads the real cache bit
and previous symbol table. It computes the retry from the two observed
sets of definitions, compares it with the Rust request and adoption,
and reconstructs the selective writes. It rejects a deleted round,
missing producers and a cleared cache bit. It also compares the observations
with five independent cold links per driver at a different image base.
