# Linker proof roadmap

The [original inventory](https://github.com/kevinheavey/bald/commit/946349e055bb643bbd4fa031fa442d8707ee88bb)
counts one stated correctness property per row. Its 104 active core properties
comprise 67 S and 37 A rows. PUB7 retired when `99d9fe471e` removed the PE
graph cache. The six B and six C properties are outside the milestone.

Read the tables below for current coverage. The historical bounded runs and
fault reports are preserved in the
[December snapshot](https://github.com/kevinheavey/bald/tree/fe7b92ba3790badc64e75854af99cfc285a5d87c/clanker-docs).
Only proofs with current evidence count toward the milestone.

The [GNU export lookup follow-up](gnu-export-lookup.md) combines ordering,
serialization of four ELF sections and lookup outside this milestone.
The [cross-stage proofs](proof-compositions.md) extend that work to ELF
headers, relocation tables, incremental repair, section liveness, branch
placement and PDB streams. Their bounds and results are recorded separately.

The [ELF history certificate](link-certificate.md) combines ordinary
binding, archive selection, section GC, relocation and fallback proofs
with offline validation of actual incremental and fresh executables.

## Original work order

1. **Patch admission.** PUB1, PUB2, PUB4. Check the bytes a repair may touch,
   the outstanding binding obligations, then the rows admitted to the cache.
   Require successful replay and clean refusal. Compare one accepted edit and
   one declined edit with fresh links.
2. **Allocation and read boundaries.** PDB1, MEM6, MEM3. These have small
   independent oracles and concrete branch boundaries. Start from the
   [MSF page tests](../crates/bald-pdb-msf-file/tests/pages.rs) and the
   signed and unsigned final-byte rules. Capture both sides of each boundary.
3. **Prove a write schedule once, then check the callers.** INIT1, MEM1,
   INIT16, MEM2, LAY2. First prove counts and prefix intervals. Then check
   each production caller supplies those counts and uses the assigned slots.
   A proof of the primitive alone cannot discharge a caller.
4. **Resolve and encode the same target.** RES1, RES4, PE1, ELF1, WAS4,
   MAC1. Follow selected ownership through an observable value, destination
   or emitted byte. Select cases where a wrong result could silently link.
5. Finish the remaining S rows before the remaining A rows, in document order
   within a tier. If one needs an upstream lemma, work on that prerequisite
   first. Keep the original row open. B work is optional. C rows record the
   appropriate alternative evidence.

## Accounting and exit criteria

Run `python3 scripts/check-proof-roadmap.py` to check references and count
the rows in the working tree. Add `--open` to list outstanding S and A
rows, or `--fix` to update the line numbers of functions that moved.
`scripts/check-proof-plan.sh` also audits the CLI evidence and native fault
catalog. These checks validate the inventory. Run the corresponding Lean
suite to prove a property and replay its faults.

ELF1, ELF2 and ELF8 now run with
[`scripts/check-relr-aeneas.sh PATH_TO_FORK`](relr-rust-encode.md#checking-relr-with-the-aeneas-fork).
They retain their IDs, [original faults](../scripts/relr-aeneas-mutations.tsv)
and concrete boundary cases for the [loader](../crates/bald-elf-relr/tests/loader.rs)
and [authenticated reservation](../verification/aeneas/RelrHintFaults.lean).
WAS6 runs with
[`scripts/check-wasm-aeneas.sh PATH_TO_FORK`](aeneas.md#webassembly-sections-and-memory-layout).
Its [original fault](../scripts/wasm-aeneas-mutations.tsv) rejects the
largest legal section. The [examples](../verification/aeneas/WasmExamples.lean)
also distinguish the section, alignment and addition limits.
WAS1, WAS4 and WAS7 use
[`scripts/check-wasm-reuse-aeneas.sh PATH_TO_FORK`](aeneas.md#webassembly-memory-claims-and-patch-recovery).
Their [faults](../scripts/wasm-reuse-aeneas-mutations.tsv) include all
five original edits. Each replay checks a wrong
observable result and the failure of the relevant theorem.
ELF3, ELF9, LAY7, OPT6 and DRV6 use
[`scripts/check-crates-aeneas.py PATH_TO_FORK`](aeneas.md#small-crates-from-one-catalog)
with their [original faults](../scripts/crates-aeneas-mutations.tsv).

- **S** covers silent output errors, invalid ownership, incomplete
  initialization and publication of stale state. **A** covers important
  algorithms and format or dialect rules with independent oracles. **B**
  covers lower return refinements. **C** covers questions better answered
  by an external tool, integration test or measurement.
- **Open** means no matching check was identified for the stated claim.
  A link can document related work that checks a different path.
  **Partial** means some part, smaller case or helper has evidence.
  **Lean** means a theorem over extracted Rust covers the claim and has
  a matching fault replay. Only these rows count toward completion.
  **Unsuitable** marks behavior that needs another kind of evidence.
- The checker validates source anchors, theorem names and the matching
  mutation catalog. It reports S and A separately and excludes retired
  rows. A crate split or a second proof of an existing row leaves the
  denominator unchanged.

## What the inventory measures

The initial scan at `5a16c1fbb6` inspected 1,472 first-party crate
manifests, their Rust sources, build scripts and test trees. The audit used
proof bounds, tests, caller contracts and existing verification notes to
select properties. This is a risk-based selection. Neither source
presence nor a passing helper proves all behavior of a crate.

The initialization review separately traced calls spelled `.set_len(`,
`.assume_init(` and `.assume_init_mut(` in production functions. It
distinguishes publishing values from resizing files, reading platform
structures, and reserving storage containing `MaybeUninit`. The scan found 98 such call sites. Of these, 45 map to 35 core
properties, 36 resize files, 15 consume OS results and two create storage
whose element type allows uninitialized contents. A bucket scatter into
uninitialized slots is included when the result is later read as values.
This is a defined slice of the ownership problem. Raw pointer casts and macro-generated
code need separate review. The CLI keeps its own
[family and link evidence index](cli-proof-coverage.md). SMT models under
`verification/`, fuzz targets, fixtures and third-party libraries do not add
to the core count.

## Publish and replay

| ID | Tier | State | Production code | Lean evidence | Claim and completion test |
| --- | --- | --- | --- | --- | --- |
| PUB1 | S | Lean | [output-patch-validate::checked_writes](../crates/bald-output-patch-validate/src/lib.rs#L723) | [checked_exact](../verification/aeneas/RepairRows.lean#L459) · [field_exact](../verification/aeneas/FieldRestore.lean#L211) | For any number of repairs, admission agrees with byte ownership under both overlap policies, and the rows are the repairs in order. A field is read as it was before any number of disjoint repairs. |
| PUB2 | S | Open | [output-patch-validate::validate_patch_plan](../crates/bald-output-patch-validate/src/lib.rs#L238) | — | A pending change already blocks validation. Follow two successive edits through the production transition. A change to either dependency must be discharged against the new binding before publication. Compare the final fields with fresh evaluation and cover refusal after one valid edit. |
| PUB3 | S | Open | [relink-store::latest_index](../crates/bald-relink-store/src/lib.rs#L70) | — | A torn append must never supersede the last complete generation. Use an in-memory reader over two index records, cut every suffix of the second and vary the scan window seam. Check the selected index against a backwards byte scan. Keep real interruption tests for durability. |
| PUB4 | S | Lean | [input-cache-index::decoded](../crates/bald-input-cache-index/src/lib.rs#L234) | [walk_exact](../verification/aeneas/RepeatedPaths.lean#L435) · [fill_exact](../verification/aeneas/DecodedRows.lean#L160) · [collect_exact](../verification/aeneas/DecodedRows.lean#L103) · [pieces_join](../verification/aeneas/DecodedRows.lean#L173) | For any number of rows, the slots filled by several workers join to the rows that one worker collects, and the flag tells whether all are valid. For any repeated paths and any hash collisions, a walk in row order keeps the last row with each path and adjusts it once. A list stands for the hash table. |
| PUB5 | S | Lean | [input-cache-format::decode_at](../crates/bald-input-cache-format/src/lib.rs#L418) | [entry_read](../verification/aeneas/CacheRows.lean#L57) · [row_exact](../verification/aeneas/CacheFound.lean#L121) · [stamp_belongs_to_recorded_command](../verification/aeneas/CommandStamp.lean#L12) | For any bytes and any entry number, a descriptor is given exactly if it lies inside the file, with every field from its own place. A row is given only if its path and tables lie inside the file too. |
| PUB6 | A | Open | [relink-artifact::replay](../crates/bald-relink-artifact/src/map.rs#L116) | — | A saved map belongs to one input generation and output image. Model two generations and change each identity independently. Replay must emit only matching bytes. Exercise rollback after publication with the existing filesystem tests. |
| PUB8 | A | Open | [input-patch-spans::gap_copies](../crates/bald-input-patch-spans/src/lib.rs#L32) | — | The existing eight-byte example fixes both windows. Vary two ordered windows, including empty exterior gaps, plus zero to two deletions. Check exact destination rank for every copied byte and reject deletions crossing a protected boundary. |

## Memory ownership and binary input

| ID | Tier | State | Production code | Lean evidence | Claim and completion test |
| --- | --- | --- | --- | --- | --- |
| MEM1 | S | Open | [parallel-write::par_flatten](../crates/bald-parallel-write/src/lib.rs#L236) | — | Check the serial and ordered parallel paths for three parts of lengths 0–3 with a reduced parallel threshold. Each input element must move exactly once to its serial offset and the result must preserve the requested minimum capacity. Track ownership with distinct tokens. Check non-Copy drops in a separate Rust test. |
| MEM2 | S | Lean | [layout-assign-symbols::compact_global_records](../crates/bald-layout-assign-symbols/src/lib.rs#L133) | [starts_exact](../verification/aeneas/SymbolRuns.lean#L395) · [taken_in_order](../verification/aeneas/SymbolRuns.lean#L280) · [all_chunks](../verification/aeneas/SymbolRuns.lean#L322) | For any records, order and chunk size, each run gives the records of its chunk and group in the given order, with as many as were counted, and starts where the one before it ends. The runs of a group over all chunks give each of its records once. A run yields a record's symbol and origin together. |
| MEM3 | S | Open | [input-storage::try_fill](../crates/bald-input-storage/src/lib.rs#L309) | — | Track the initialized prefix for three results in order. An error must return before the unchecked conversion of the whole slice. The section slots that point into the table are safe code. |
| MEM4 | S | Open | [elf-crel::compact_rows](../crates/bald-elf-crel/src/lib.rs#L119) | — | Extend field arithmetic to two complete compact rows and every truncated suffix. On success each exposed slot must be initialized exactly once and agree with the full-width decoder. On fallback or error no partially filled compact view may escape. Repeat for the full vector before length publication. |
| MEM5 | S | Open | [pdb-type-index::offsets](../crates/bald-pdb-type-index/src/lib.rs#L24) | — | Feed three actual record headers (4/8/4 bytes) and two independently perturbed block hints through partition and fill. Every successful offset must equal the serial walk. Require every slot to be filled before returning the table and fallback on inconsistent hints. |
| MEM6 | S | Lean | [binary-read::read_uleb128](../crates/bald-binary-read/src/leb128.rs#L55) | [read_uleb128_decodes](../verification/aeneas/LebUnsigned.lean#L148) · [read_sleb128_decodes](../verification/aeneas/LebSigned.lean#L229) · [uleb128_2_or_3_agrees](../verification/aeneas/LebShort.lean#L47) | For bytes of any length and any start, both readers give the value, the error and the exact consumed prefix that the sum of the base-128 digits defines, for padded, truncated and overflowing encodings. The short reader takes just the two- and three-byte numbers. |
| MEM7 | A | Open | [input-archive-index::bsd_endian](../crates/bald-input-archive-index/src/insertion.rs#L70) | — | For six ranlib entries sharing a short string table compare emitted names in both byte orders with independent NUL scans. Exercise the switch to the NUL index. Include truncated count fields, out-of-range names and missing terminators. Respect the reader's actual fallback policy. |
| MEM8 | A | Open | [input-name::load_partial_word](../crates/bald-input-name/src/lib.rs#L166) | — | Check every valid short tail against a byte-at-a-time load with the same padding. Probe total buffer lengths on both sides of eight and positions at the slice end. Keep target-specific SIMD checks in native tests. |
| MEM9 | A | Lean | [icf-partition::partition_serial](../crates/bald-icf-partition/src/lib.rs#L513) | [partitioned](../verification/aeneas/IcfClasses.lean#L228) | Any number of items below `u32::MAX`, any hash collisions and the earliest equal class. The proof offers items to `representative` in order, with a function for the bucket map. Candidate equality is a separate obligation. |
| MEM10 | A | Lean | [ragged-table::with_bounds](../crates/bald-ragged-table/src/dense.rs#L11) | [isolation](../verification/aeneas/DenseHistory.lean#L75) · [bounds](../verification/aeneas/DenseInit.lean#L23) | On a 64-bit host, every u64 interval and slot budget, including the top address and full-span overflow. For arbitrary histories of in-range insertions and unrestricted reads and removals, prove each reply and the final contents at every key. Assume successful allocation. |

## Resolution and liveness

| ID | Tier | State | Production code | Lean evidence | Claim and completion test |
| --- | --- | --- | --- | --- | --- |
| RES1 | S | Partial | [resolve-shards::resolve_phase1](../crates/bald-resolve-shards/src/lib.rs#L47) | [observe_exact](../verification/aeneas/ReferenceState.lean#L44) · [references_exact](../verification/aeneas/ReferenceState.lean#L120) | Single-name ordinary binding does not establish sharded order. For two shards and three files, compare emitted occurrences and the winning definition with a command-order fold. Force a routing collision, a weak-to-strong transition and a duplicate strong definition. |
| RES2 | S | Open | [resolve-comdat::drop_link_order_dependents](../crates/bald-resolve-comdat/src/lib.rs#L283) | — | For two competing groups and a linked section outside the losing group, check the drop mask and byte accounting against a set keyed by section identity. Include a section already dropped so its bytes cannot be counted twice. |
| RES3 | S | Partial | [gc-state::group_ring](../crates/bald-gc-state/src/lib.rs#L50) | [closure](../verification/aeneas/Walk.lean#L231) · [ring_exact](../verification/aeneas/GroupRing.lean#L174) · [visits](../verification/aeneas/GroupRing.lean#L112) | For any disjoint groups, following the ring from a member visits precisely its group, and a section outside has no successor. The edge closure proof holds for any graph. A section that two groups list is not covered. |
| RES4 | S | Lean | [icf-refine::targets_equal](../crates/bald-icf-refine/src/lib.rs#L228) | [equal_exact](../verification/aeneas/TargetRecords.lean#L726) · [packed_back](../verification/aeneas/TargetRecords.lean#L534) · [pool_exact](../verification/aeneas/TargetRecords.lean#L649) | False equality can fold calls to different destinations. For any two targets of any kind, in two words or in the pool, the comparison holds exactly for candidates of one class at one offset and for other targets with equal fields. The words of each kind give every field back, and a pool entry is found whatever is stored after it. |
| RES5 | S | Open | [resolve-extract-onepass::decide](../crates/bald-resolve-extract-onepass/src/lib.rs#L305) | — | When the one-pass archive shortcut accepts, selected members and their order must match serial unresolved-demand processing. Bound to two providers and one consumer, varying weak demand, earlier definitions and a later dependency. Allow safe abstention and require a reachable fast path. |
| RES6 | A | Lean | [dso-gnu-hash::find_hashed](../crates/bald-dso-gnu-hash/src/lib.rs#L401) | [find_exact](../verification/aeneas/HashedNames.lean#L622) · [scans_agree](../verification/aeneas/HashedNames.lean#L688) | For any symbols, versions and table, a lookup gives the first strong default definition in its bucket's chain, or else the first weak one, and answers an explicit version from the same chain. If the chains hold every visible definition, a scan of all symbols gives the same. The filter needs both bits of the hash in either word size. |
| RES7 | A | Lean | [gc-unwind::expand_live_dependents](../crates/bald-gc-unwind/src/lib.rs#L205) | [one_pass](../verification/aeneas/UnwindPass.lean#L205) · [fixpoint](../verification/aeneas/UnwindPass.lean#L220) | For any records and any ordinary edges, a pass reports a change exactly if it marked something, even if that has no edges of its own. Passes and expansions that end with an unchanged pass mark exactly the least fixed point. |
| RES8 | A | Open | [version-script-exact::get](../crates/bald-version-script-exact/src/lib.rs#L133) | — | Three indexed spellings, one repeated name and colliding hashes must give the same node as a serial version-script lookup under the selected precedence. Check the longest-name shortcut and a missing name. |
| RES9 | A | Lean | [input-dedup::shift_positions](../crates/bald-input-dedup/src/lib.rs#L51) | [boundaries_follow_the_kept_inputs](../verification/aeneas/KeptInputs.lean#L106) | For any number of inputs and sorted removals, the pass keeps exactly the inputs that are not removed, and each boundary, including the one-past-end position, moves to the number of kept inputs before it. |

## Layout, scripts and ELF emission

| ID | Tier | State | Production code | Lean evidence | Claim and completion test |
| --- | --- | --- | --- | --- | --- |
| LAY1 | S | Lean | [layout-placement::remap_boundary](../crates/bald-layout-placement/src/lib.rs#L335) | [remap_boundary_exact](../verification/aeneas/DelTable.lean#L234) · [remap_boundary_mono](../verification/aeneas/DelTable.lean#L285) | For a table of any size, adjacent and empty ranges included, a boundary moves down by exactly the deleted bytes before it, so one inside a deletion collapses to its start. Boundaries keep their order. |
| LAY2 | S | Lean | [layout-dyn-gnu-order::bucket_order](../crates/bald-layout-dyn-gnu-order/src/lib.rs#L177) | [coarse_exact](../verification/aeneas/ExportOrder.lean#L742) · [stable](../verification/aeneas/ExportOrder.lean#L1005) · [slots_perm](../verification/aeneas/ExportOrder.lean#L63) | For any symbols, runs, groups and shift, each run writes its positions to their slots in the stable sort by group, whichever run goes first, and no slot is written twice or left out. Sorting each group by the low bits then puts every position at its stable rank by bucket. |
| LAY3 | S | Open | [layout-script-regions::check_spent](../crates/bald-layout-script-regions/src/lib.rs#L67) | — | A MEMORY region can overflow before relaxation and fit afterwards. Feed final cursors from two placements through usage accounting and rejection. Compare to wide endpoints, including an exact fit, one byte over and deletion removing a provisional excess. |
| LAY4 | A | Open | [script-expr::binary](../crates/bald-script-expr/src/eval.rs#L206) | — | For addition and subtraction across number, location and section-relative operands, check the resulting base, numeric value or diagnostic against a table derived from both dialects. Include different sections, same-section cancellation and one wrap boundary. |
| LAY5 | A | Lean | [script-number::scan_for](../crates/bald-script-number/src/lib.rs#L16) | [gnu_exact](../verification/aeneas/ScriptNumbers.lean#L663) · [gnu_dollar](../verification/aeneas/ScriptNumbers.lean#L693) · [lld_exact](../verification/aeneas/ScriptNumbers.lean#L743) · [scaled_longest](../verification/aeneas/ScriptTokens.lean#L116) | For any source text, the GNU scanner takes the longest prefix that `ldlex.l` reads as a number, with that number's value, or saturated if it does not fit. A `$` starts a number only if a symbol's name would be no longer. The lld scanner takes the whole word and gives an error exactly if `parseInt` does not read it. |
| LAY6 | A | Open | [script-file-match::matches_for](../crates/bald-script-file-match/src/lib.rs#L174) | — | An archive member, its containing file and a stand-alone file can share a basename. Compare selection with a table of explicit selectors and exclusions in both dialects. Include an unbound registration and a second matching pattern. |
| LAY7 | A | Lean | [input-rank::place](../crates/bald-input-rank/src/lib.rs#L94) | [place_least](../verification/aeneas/InputRanks.lean#L175) | From any state, for any rank and last position, the shift is the least that keeps the order. It is refused exactly when no rank is left, and a repeated rank keeps its shift. Covers scripts of any length. |
| ELF1 | S | Lean | [elf-relr::encode_words](../crates/bald-elf-relr/src/lib.rs#L109) | [ordinaryLoader](../verification/aeneas/RelrLoader.lean#L30) · [elf64Pair](../verification/aeneas/RelrShape.lean#L48) · [elf64Windows](../verification/aeneas/RelrShape.lean#L79) | For either ELF class, decode arbitrary even, in-width inputs to exactly the sorted distinct sites. Check the first literal, word width, no empty bitmap and the output length bound. Check exact ELF64 pairs and two consecutive windows. |
| ELF2 | S | Lean | [elf-relr::encode_auth](../crates/bald-elf-relr/src/lib.rs#L43) | [authLoader](../verification/aeneas/RelrLoader.lean#L42) | Decode authenticated RELR for arbitrary even u64 addresses, including duplicate, unsorted and mixed-residue inputs. Check the first literal, nonempty bitmaps, output length bound and checked cursor overflow. |
| ELF3 | S | Lean | [riscv-encoding::set_branch](../crates/bald-riscv-encoding/src/lib.rs#L128) | [fits_branch_iff](../verification/aeneas/RiscvBranch.lean#L78) · [set_branch_field](../verification/aeneas/RiscvBranch.lean#L142) · [set_jal_field](../verification/aeneas/RiscvBranch.lean#L152) · [set_rvc_branch_field](../verification/aeneas/RiscvBranch.lean#L162) · [set_rvc_jump_field](../verification/aeneas/RiscvBranch.lean#L172) · [pair_reaches](../verification/aeneas/RiscvBranch.lean#L215) | Stub displacement evidence leaves branch fields open. Decode the production branch, JAL and compressed forms for every representable even displacement. Check opcode and register bits, and compare reach guards with signed limits including adjacent failures. |
| ELF4 | S | Lean | [aarch64-memtag::encode_descriptor](../crates/bald-aarch64-memtag/src/lib.rs#L137) | [descriptor](../verification/aeneas/MemtagDescriptor.lean#L143) · [describe_piece](../verification/aeneas/MemtagDescriptor.lean#L124) | For every address, size and end of the last range, refuse exactly the entries which the format cannot describe, and leave the cursor alone. Read the header and the extended count back with an independent reader. |
| ELF5 | S | Lean | [aarch64-memtag::encode_descriptors](../crates/bald-aarch64-memtag/src/lib.rs#L105) | [encoded](../verification/aeneas/MemtagRun.lean#L369) · [decoded](../verification/aeneas/MemtagRun.lean#L42) | For any number of entries in any order, with aliases, the bytes are those of the sorted, distinct run, which reads back. An overlap is refused. |
| ELF6 | A | Lean | [arm-a8::scan](../crates/bald-arm-a8/src/lib.rs#L93) | [scanned](../verification/aeneas/PageScan.lean#L308) | For Thumb code of any length and address in either byte order, compare the hits and their order with a walk over whole instructions. A halfword at a page edge may be the tail of a wide instruction. Includes a truncated final instruction. |
| ELF7 | A | Open | [veneer-bins::between](../crates/bald-veneer-bins/src/lib.rs#L300) | — | With two bin boundaries and three calls, compare with a linear filter on overlapping bins for nonempty queries. Include equal offsets and the upper boundary. Allow extra calls from the boundary bins but never omit a call inside the requested interval. |
| ELF8 | A | Lean | [aarch64-auth-relr::next_hints](../crates/bald-aarch64-auth-relr/src/lib.rs#L26) | [reservationRebound](../verification/aeneas/RelrAuthRetry.lean#L55) | Two successive arbitrary-width reservation decisions. Shrinking the packed count forces permanent fallback and zero reservation. Check exact settlement and a rebound. |
| ELF9 | A | Lean | [elf-loongarch::merge_eflags](../crates/bald-elf-loongarch/src/lib.rs#L159) | [merge_eflags_consensus](../verification/aeneas/LoongPage.lean#L339) | For any number of arbitrary words in any order check unknown bits and pairwise ABI agreement. Valid inputs preserve the union of version and modifier bits. |
| ELF10 | A | Lean | [arm-a8::encode](../crates/bald-arm-a8/src/lib.rs#L139) | [encoded](../verification/aeneas/PageBranch.lean#L196) · [decoded](../verification/aeneas/PageBranch.lean#L369) · [word_run](../verification/aeneas/PageScan.lean#L55) | Compare every bit of the four Thumb branch forms with the architecture's formats, for any legal condition. A branch is refused exactly when its target is out of signed reach, with the BLX PC rule. Decoding returns the same kind and target. Words are read in both byte orders. |

## PE, COFF and PDB

| ID | Tier | State | Production code | Lean evidence | Claim and completion test |
| --- | --- | --- | --- | --- | --- |
| PE1 | S | Lean | [pe-reloc-field::write_relative32](../crates/bald-pe-reloc-field/src/lib.rs#L54) | [apply_follows](../verification/aeneas/PeRelocApply.lean#L741) | Every relocation type, target, site, image base and addend agrees with the reference linker's rule, and a refusal changes nothing. The six REL32 biases are one case. |
| PE2 | S | Open | [pe-range-thunks::route](../crates/bald-pe-range-thunks/src/lib.rs#L518) | — | Two sites share one reserved thunk. Check who initializes its bytes when the designated writer itself reaches the target. Decode both routes and require a unique thunk writer and reachable destinations. |
| PE3 | S | Lean | [pe-pseudo-reloc::apply_narrow_address](../crates/bald-pe-pseudo-reloc/src/lib.rs#L330) | [narrow_exact](../verification/aeneas/PseudoField.lean#L218) | For a table of any number of reservations in input order, only a relocation at a reserved site, against an ordinary address and of the 32-bit address type of x64 or ARM64, may wrap. Its field then gets the sum modulo 4 GiB and a HIGHLOW record of the site. Everything else changes nothing. |
| PE4 | S | Open | [pe-incr-reserve::reserve](../crates/bald-pe-incr-reserve/src/lib.rs#L65) | — | The shift helpers leave alias propagation open. Model one raw prefix, a virtual tail, a COMMON and an alias. Verify section extent, unchanged raw positions and consistent aligned movement at every consumer of the shift. |
| PE5 | A | Lean | [pe-gnu-reach::overflows](../crates/bald-pe-gnu-reach/src/lib.rs#L75) | [overflows_exact](../verification/aeneas/GnuReach.lean#L149) | For every machine, type, address and addend, the check refuses exactly the fields that integer arithmetic puts out of BFD's reach. It covers i386's wrapped distance, AMD64's absolute ADDR32NB with a cancelling addend, and the undefined weak target that a plain REL32 may miss. |
| PE6 | A | Open | [pe-incr-ordered-record::runs](../crates/bald-pe-incr-ordered-record/src/ordinary.rs#L7) | — | The first run proof fixes three starts. Walk the entire fold of four ordered ranges with varying starts, owners and flags. Compare every cut with a maximal chain, including a 64 or 65 byte gap after a nested range. |
| PE7 | A | Lean | [pe-write-plan::section_at_rva](../crates/bald-pe-write-plan/src/lib.rs#L872) | [section_exact](../verification/aeneas/SectionAt.lean#L158) | For any number of sections with arbitrary u64 geometry and numbers, the answer is the numbered one that holds the address and starts first, or the first of those in the list. The end is that of unbounded numbers. |
| PE8 | S | Lean | [pe-gnu-reach::apply_relative](../crates/bald-pe-gnu-reach/src/lib.rs#L46) | [relative_exact](../verification/aeneas/GnuReach.lean#L319) | For a file of any size and any site, target, field offset and type, the fast path stores the exact signed displacement and leaves every other byte alone, or changes nothing and says so. |
| PDB1 | S | Lean | [pdb-msf-write::allocate_blocks](../crates/bald-pdb-msf-write/src/write.rs#L56) | [allocate_exact](../verification/aeneas/PageRuns.lean#L420) · [pages_first](../verification/aeneas/PageRuns.lean#L57) | For any cursor, count and page size of at least four bytes, both paths return the first pages that no free-page map uses, in order, and the cursor after them. They fail exactly if that cursor exceeds 32 bits. |
| PDB2 | S | Open | [pdb-msf::unaliased](../crates/bald-pdb-msf/src/msf.rs#L560) | — | A page union loses multiplicity. With two streams and two directory pages require rejection of repeated ownership within or across streams and metadata. Check map slots and out-of-file references against an independent multiset. |
| PDB3 | A | Open | [pdb-dbi::build_file_info](../crates/bald-pdb-dbi/src/lib.rs#L413) | — | The proof supplies a header and first-owner indices. Derive counts and offsets for three modules including an empty one and repeated names. Decode independently and check unique bytes, relative offsets and padding. Keep the real empty-module regression. |
| PDB4 | A | Open | [pdb-index::first_occurrences](../crates/bald-pdb-index/src/index.rs#L274) | — | Bridge the shard visitor to the production equality decisions. Use colliding hashes with different full byte strings, one late duplicate and two chunks. Every row must name its first equal string independently of partition. |
| PDB5 | A | Open | [pdb-dbi::checksum_offsets](../crates/bald-pdb-dbi/src/lib.rs#L339) | — | Two modules with independently padded names, three records and two orders. Both end-relative checksum pointers must land at the emitted fields. Only the first input for each module owns the extra pointer. |

## Mach-O and WebAssembly

| ID | Tier | State | Production code | Lean evidence | Claim and completion test |
| --- | --- | --- | --- | --- | --- |
| MAC1 | S | Lean | [macho-linkedit::append_parallel](../crates/bald-macho-linkedit/src/lib.rs#L321) | [plan_exact](../verification/aeneas/MachoLinkeditPlan.lean#L250) · [tile_exact](../verification/aeneas/MachoLinkeditPlan.lean#L276) | For any number of pieces of any size, there is a plan exactly if the pieces that have bytes follow one another behind the image and end within the file. Its jobs then write each byte of the file's new part once, from the piece that has it, or as a zero. |
| MAC2 | S | Open | [macho-strtab::write](../crates/bald-macho-strtab/src/lib.rs#L133) | — | For three chunks that share names, claimed in any order, check each row's offset, byte and NUL against a serial table: a name is stored once, by the first chunk that names it, at the offset that every later chunk computes for it. |
| MAC3 | S | Lean | [macho-thunks::route](../crates/bald-macho-thunks/src/lib.rs#L598) | [thunks_arrive](../verification/aeneas/MachoThunkRoutes.lean#L409) · [islands_are](../verification/aeneas/MachoThunkPlaces.lean#L761) | For any branches of an output section, each goes to its target or to a thunk where the file has code that jumps there, also if the branch that writes the thunk goes straight to the target. One branch writes each thunk, and no two overlap. It takes as given that branches with one name get one address, and that nothing else writes there. |
| MAC4 | A | Lean | [macho-incr-exports::lookup](../crates/bald-macho-incr-exports/src/lib.rs#L408) | [lookup_seeks](../verification/aeneas/MachoExportFind.lean#L125) · [lookup_reads](../verification/aeneas/MachoExportFind.lean#L312) | For any bytes and any name, on a 64-bit host, the lookup answers what a walk with the reference's readers answers: the export, that there is none, or that a node on the way is malformed. Other nodes do not matter. If the reference can read the whole trie, its exports are plain and no two edges of a node start alike, the lookup gives the export that the reference lists under the name. |
| MAC5 | A | Open | [macho-incr-image::write_inner](../crates/bald-macho-incr-image/src/overlay.rs#L77) | — | Carry two overlapping writes through page lookup and readback. Force a write equal to backing bytes after a dirty write. Compare the complete visible image with serial updates and check unchanged state after an overrun. |
| MAC6 | A | Lean | [macho-unwind::read_encoded](../crates/bald-macho-unwind/src/lib.rs#L265) | [value_read](../verification/aeneas/FrameValue.lean#L219) · [size_read](../verification/aeneas/FrameValue.lean#L197) | For every encoding, section, offset and section address, the value and the width are those of the reference's frame reader, and both refuse the same pointers. The claim ends at decoding one pointer. |
| WAS1 | S | Lean | [wasm-incr-reframe::large_section](../crates/bald-wasm-incr-reframe/src/lib.rs#L146) | [resolve](../verification/aeneas/ReframeRoute.lean#L28) · [search](../verification/aeneas/ReframeSearch.lean#L26) · [cutover](../verification/aeneas/ReframeCutover.lean#L42) · [priority](../verification/aeneas/ReframeFixture.lean#L39) | Prove first-containing-section lookup on any ordered disjoint spans, including gaps and empty ranges. Follow headers, payloads, fields and body predecessors through the production caller. Recover the two-section oracle and the independent stride formula on both sides of the 32-section cutoff. |
| WAS2 | S | Lean | [wasm-tables::layout](../crates/bald-wasm-tables/src/tables.rs#L200) | [layout_ok](../verification/aeneas/WasmTableLaid.lean#L308) | Whether the linker makes the table of functions first or last or imports it, that table has its own number, and exactly the symbols of its name get it. Two defined tables have one number only if they are one table. All references to one import have one number. Any symbols, on both sides of the choice between legacy and append modes. |
| WAS3 | S | Open | [wasm-segments::containing_or_end](../crates/bald-wasm-segments/src/segments.rs#L269) | — | Check the constructor and query on overlap, adjacent and gap layouts, each with an empty segment. For any address, earliest containment beats the last exact end. Check every end write and project the map onto the query key. Test the full map natively. |
| WAS4 | S | Lean | [wasm-replace-check::claim](../crates/bald-wasm-replace-check/src/indices.rs#L160) | [fresh](../verification/aeneas/ClaimHistory.lean#L51) · [predecessor](../verification/aeneas/ClaimOrder.lean#L36) · [accept](../verification/aeneas/ClaimAccept.lean#L25) · [exclusive](../verification/aeneas/ClaimSingle.lean#L19) | Prove the exact set of disjoint ranges and every decision for arbitrary sequences from an empty map. Reserve at least one byte, allow adjacency, reject overflow and preserve all earlier claims on refusal. Check every query bound after one insertion. |
| WAS5 | A | Open | [wasm-binary::i33_multibyte](../crates/bald-wasm-binary/src/binary.rs#L103) | — | Independently sign-extend one to five payload groups. Accept only in-range i33 values and check consumption at the fifth byte, every truncated prefix and an overlong continuation. Include the signed minimum and the largest unsigned index. |
| WAS6 | A | Lean | [wasm-memory-layout::place_allocations](../crates/bald-wasm-memory-layout/src/common.rs#L35) | [ranges](../verification/aeneas/WasmLayout.lean#L62) · [wide](../verification/aeneas/WasmWide.lean#L8) · [includeMaxima](../verification/aeneas/WasmCommon.lean#L21) · [allSlots](../verification/aeneas/WasmSequence.lean#L53) | Combine alignment and size maxima independently. Prove minimal aligned placements and cursor bounds for arbitrary sequences, including the exact writeback on each error. Compare all u64 sizes and powers below 64 against both section and memory limits. |
| WAS7 | A | Lean | [wasm-partial-patch::decode](../crates/bald-wasm-partial-patch/src/reuse.rs#L135) | [roundTrip](../verification/aeneas/PatchRecovery.lean#L47) · [malformed](../verification/aeneas/PatchRecovery.lean#L29) · [onePrefix](../verification/aeneas/PatchPrefix.lean#L13) | Recover every byte and field for arbitrary bodies and relocation lists whose encoding fits usize. Reject invalid kinds, out-of-bounds fields, incomplete records and count mismatches. Check every truncation of a single-row frame with an arbitrary declared count. |

## Driver, metadata and shared algorithms

| ID | Tier | State | Production code | Lean evidence | Claim and completion test |
| --- | --- | --- | --- | --- | --- |
| DRV1 | S | Open | [llvm-lto-policy::ordered](../crates/bald-llvm-lto-policy/src/resolution.rs#L6) | — | Two modules with two symbols each. Compare named and ordered resolution encodings with a per-file reference, including differing symbol orders. Reject wrong module counts, wrong ordered lengths and missing required mappings. Preserve the discarded-symbol exception. |
| DRV2 | A | Lean | [driver-options-trie::lookup](../crates/bald-driver-options-trie/src/lib.rs#L27) | [recognize](../verification/aeneas/CliTrieLookup.lean#L83) · [exactWins](../verification/aeneas/CliTriePolicy.lean#L10) | For any table and any argument, each vocabulary keeps its own longest match, and a complete name wins over a shorter joined prefix. The command-line suite uses the same proof. |
| DRV3 | A | Open | [response::expand_cli](../crates/bald-response/src/lib.rs#L260) | — | Check two-level expansion for five fixed Unix ld.lld commands with fixture reads. Connect CLI dispatch, file expansion, tokenization and the shared traversal using checked storage and verified transitions. Compare every output token, including escaped markers, missing files and an empty child. |
| DRV4 | A | Lean | [eh-frame-rewrite::locations](../crates/bald-eh-frame-rewrite/src/cfi.rs#L21) | [offsets_exact](../verification/aeneas/CfiWalk.lean#L394) · [instruction_exact](../verification/aeneas/CfiWalk.lean#L185) | For any call frame program and any width up to eight bytes, the offsets are those of the set-location operands that an independent walk by a table of operand kinds finds, in order. A truncated operand, an oversized expression or an unknown instruction gives the error of its kind. |
| DRV5 | A | Lean | [eh-frame-read::next](../crates/bald-eh-frame-read/src/lib.rs#L186) | [step](../verification/aeneas/EhFrameRecords.lean#L171) · [final](../verification/aeneas/EhFrameRecords.lean#L314) | For any section and byte order, each step returns the record, terminator, padding or error at the cursor, in either DWARF format, and moves the cursor to that item's end. Lengths past the section are rejected without wrapping. After an error or the end, nothing more is returned. |
| DRV6 | A | Lean | [bumpalloc-classes::class_of](../crates/bald-bumpalloc-classes/src/lib.rs#L17) | [least_sufficient_bucket](../verification/aeneas/ClassBucket.lean#L188) | Every positive request through the magazine limit selects the least sufficient class, for any power-of-two limit from 2 KiB to 512 MiB. Reclassifying the resulting capacity preserves the class. |
| DRV7 | A | Open | [call-graph-sort::new](../crates/bald-call-graph-sort/src/cdsort.rs#L87) | — | For all f64 score bits and tie-break tuples compare cached key ordering with the total order of negated scores. Includes signed zero and NaN representations. |

## Optional refinements

The [trace test](../crates/bald-timing/tests/trace.rs) checks actual UTF-8
serialization through the timer and output transaction. A JSON parser
recovers all 1,112,064 Unicode scalar values in 1,086 batches as well as
2,049 short names including the empty name. This complements the Lean
proof, which reasons about scalars at the formatter boundary.

| ID | Tier | State | Production code | Lean evidence | Claim and completion test |
| --- | --- | --- | --- | --- | --- |
| OPT1 | B | Open | [call-graph-sort::remove_at](../crates/bald-call-graph-sort/src/cdsort/queue.rs#L73) | — | Remove any member of a valid six-edge heap, replace it under the same ID and pop the minimum. Compare survivors, reverse indices and heap order after each step against a flat list with IDs assigned by initial position. |
| OPT2 | B | Lean | [input-cache-merge-scan::encode_into](../crates/bald-input-cache-merge-scan/src/lib.rs#L97) | [new_exact](../verification/aeneas/MergeScanBlob.lean#L519) · [encode_exact](../verification/aeneas/MergeScanBlob.lean#L625) · [read_back](../verification/aeneas/MergeScanBlob.lean#L664) | For any number of sections with tables of any length, the planner accepts exactly the well-formed sections whose blob fits, and the encoder stores the head and each section at its aligned place. Padding keeps its old bytes, and a buffer of another length stays as it was. The decoder is outside this row. |
| OPT3 | B | Open | [pool-topology::distinct_core_mask](../crates/bald-pool-topology/src/lib.rs#L560) | — | For two sibling classes across a machine-word boundary, compare every selected bit to the capped list of lowest allowed members. Retain the six-CPU checks including malformed groups. |
| OPT4 | B | Open | [pdb-index::compare](../crates/bald-pdb-index/src/index.rs#L37) | — | Check length precedence at the folded comparator's public caller and the first differing byte after a shared word prefix. Include unequal tails with one full word and retain the nine-byte case. |
| OPT5 | B | Lean | [timing::json_escape](../crates/bald-timing/src/lib.rs#L339) | [escaped_name_reads_back](../verification/aeneas/JsonName.lean#L201) | For a name of any length, what is written between the quotes reads back as the same characters with an independent JSON string reader. Only a failed write can end it early. |
| OPT6 | B | Lean | [input-rank::scan_ranks](../crates/bald-input-rank/src/lib.rs#L17) | [scan_ranks_count](../verification/aeneas/InputRanks.lean#L137) | For any number of inputs with any groups and a base with room for one step each, every rank counts the ungrouped inputs and group starts so far. |

## Use other evidence

The following native checks ran on Linux x86-64 based on `f85ed480bd`.
They do not contribute to the core count.

- **ALT1**. [Fault injection and child exits](../crates/bald-atomic-write/src/failures.rs)
  exercise metadata, exchange and rename errors on a real filesystem.
  For each API the parent reopens the file after the child stops at creation,
  partial write, complete write and publication before cleanup. Compare
  the entire old or new file and any remaining temporary file. Ignoring
  a rename error or writing the destination early failed these checks.
  This establishes visibility after process exit on the live filesystem.
  Power loss and persistence after reboot remain untested.
- **ALT2**. [Two jobserver clients](../crates/bald-jobserver-unix/src/lib.rs#L508)
  compete for two distinct bytes in one FIFO. The child shuts down with
  both leased and a third request pending. It must finish within the
  deadline and return each byte once. Losing a byte failed the count.
  This covers cancellation, excluding abrupt death.
- **ALT3**. [LLVMgold host comparison](../crates/bald-lto-index/tests/plugin_hosts.rs)
  offers two bitcode modules separated by an unclaimed input. Local
  and isolated hosts must agree on the claimed indices, symbol names
  and every generated object byte. With `disable-output`, an isolated
  child exits before replying. The caller must report that exit.
  Misassigned symbols, duplicated objects and a bare EOF each failed
  their corresponding comparison.
  Tested with LLVM 18 on x86-64 Linux. The test needs llvm-config,
  llvm-as and LLVMgold. Other plugins and target machines are outside it.
- **ALT4**. [Reference decoder](../crates/bald-debug-compress/tests/levels.rs#L132)
  checks five Zstandard streams with one to three frames, including empty input.
  The zstd 1.5.7 CLI recovered every byte and rejected 15 damaged
  streams with truncation, checksum or magic errors. Keeping just the
  first frame failed on the first multi-frame input. Hosts without
  the CLI skip this independent check.
- **ALT5**. The [worker sweep](BENCHMARKS.md#automatic-workers-with-warm-and-evicted-inputs)
  compares automatic selection to explicit widths under identical flags.
  The local smoke test used an existing debug binary and a 4 MiB ELF
  input with automatic, one and two workers. Both runs produced the same
  bytes, with 100% and 0% measured input residency. This host has five
  visible CPUs and a four-CPU quota. It cannot reach the 12-worker
  threshold. Release timings on the representative corpus across larger
  hosts remain open. The policy is unchanged.
- **ALT6**. [Two waiting workers](../crates/bald-output-populate/src/lib.rs#L267)
  exercise a single stop or release signal before or after waiting,
  at both start and progress gates. A further 100 races exercise
  notification during entry to the wait. Waking only one blocked
  worker failed the deadline. These schedules do not exhaust all
  possible interleavings.

The ALT2 and ALT6 tests each passed 50 repeated runs. The optimized
x86-64 instructions for the file replacement, jobserver and output
preparation paths matched the previous implementations.

| ID | Tier | State | Production code | Lean evidence | Claim and completion test |
| --- | --- | --- | --- | --- | --- |
| ALT1 | C | Unsuitable | [atomic-write::replace_impl](../crates/bald-atomic-write/src/lib.rs#L50) | [exchanged](../verification/aeneas/PublishOnce.lean#L39) · [ordinary](../verification/aeneas/PublishOnce.lean#L68) · [irregular](../verification/aeneas/PublishOnce.lean#L77) · [fallback](../verification/aeneas/PublishOnce.lean#L92) | Lean proves the order of publication and its errors for arbitrary operations. A native test tries every combination of outcomes with a model of cleanup. Fault injection, child exits and concurrent readers check visibility on a live filesystem. Durability across power loss depends on filesystem persistence semantics. |
| ALT2 | C | Unsuitable | [jobserver-unix::run](../crates/bald-jobserver-unix/src/lib.rs#L173) | [cancellation_exact](../verification/aeneas/TokenStream.lean#L59) · [send_exact](../verification/aeneas/TokenStream.lean#L160) | Lean checks byte accounting and retries, for any number of tokens. Loom checks shutdown interleavings. Progress still depends on real pipe scheduling and wakeups, exercised by the timed two-process FIFO test. |
| ALT3 | C | Unsuitable | [lto-index::claim_many](../crates/bald-lto-index/src/host.rs#L57) | [rejected](../verification/aeneas/SessionDrain.lean#L34) · [drained](../verification/aeneas/SessionDrain.lean#L50) | Lean checks callback order and draining after an error, for a batch of any length. Native tests compare the real plugin hosts, generated code and process failures. The pure resolution ordering rule is tracked in DRV1. |
| ALT4 | C | Unsuitable | [debug-compress::zstd](../crates/bald-debug-compress/src/lib.rs#L81) | [unpacked](../verification/aeneas/RunRestore.lean#L339) · [combined](../verification/aeneas/AdlerJoin.lean#L74) | Lean checks cache reconstruction and checksum composition. Independent Zstandard and zlib decoders exercise real streams and damaged inputs. |
| ALT5 | C | Unsuitable | [pool-policy::automatic_route](../crates/bald-pool-policy/src/lib.rs#L359) | [automatic](../verification/aeneas/PoolRoutes.lean#L108) · [single](../verification/aeneas/PoolRoutes.lean#L231) · [refinement](../verification/aeneas/PoolRoutes.lean#L303) · [explicit](../verification/aeneas/PoolRoutes.lean#L337) | Lean proves the worker budgets and route thresholds. Measure actual latency with matched release sweeps under verified residency. Wider hosts and the Mold captures are needed to tune the policy. |
| ALT6 | C | Unsuitable | [output-populate::wait_for_progress](../crates/bald-output-populate/src/control.rs#L237) | — | Loom checks bounded interleavings for start, progress, file growth and cancellation. Native tests exercise the real condition variable. Scheduler fairness and arbitrary worker counts remain outside both checks. |

### ALT1 publication and cleanup

The [production publication code](../crates/bald-atomic-write/src/lib.rs#L70)
makes the decisions for both APIs. [Lean](../verification/aeneas/PublishOnce.lean)
proves them for any files, errors and operations. Only a completed write can
reach publication, exchange is attempted only for a known regular file, and
a failed exchange falls back to the rename. An operation that a theorem does
not mention can panic, so the code does not run it. Only a successful rename
disarms the guard.

Lean does not run destructors. A [native test](../crates/bald-atomic-write/src/outcomes.rs)
tries every combination of outcomes with a missing destination, regular
file, directory or symlink.
Its model treats a failed write as a partial image and successful rename
and exchange as atomic. After exchange the guard removes the old
generation. After rename a different creator can immediately reuse the
source name, and the guard must leave it alone. A second test runs all
outcomes with the real `TempPath`. The rename operation consumes the guard
and disables cleanup on success because `TempPath::keep` can set attributes
at that name on Windows, which the fault injection checks there.

On Linux x86-64 all 13 native tests passed 50 consecutive runs on
OverlayFS and a separate run on tmpfs.

- [Faults and interruptions](../crates/bald-atomic-write/src/failures.rs)
  include failing rename after failed metadata lookup and recreating the
  temporary name with a read-only file. A child exits at each of four
  stages with either API and both absent and existing destinations.
- The [reader race](../crates/bald-atomic-write/tests/exchange.rs) now
  exercises both APIs. The [overlap test](../crates/bald-atomic-write/tests/overlap.rs)
  pauses two writers after 4,095 bytes, then releases them in turn.
  Eight cases cover both APIs for each writer and acceptance or rejection
  of the second image. Fresh opens see the latest successful publication.
  Handles opened earlier retain their complete generation. A syscall trace
  confirmed six ordinary renames and six successful exchanges in one run.

In isolated copies, the native tests also caught truncating the image,
ignoring the writer's error, exchanging a symlink and leaving the guard
armed after rename.

The native checks cover the live filesystem. Power loss, persistence after
reboot and platform-specific behavior on other hosts remain outside this run.
Reproduce the proofs, mutation checks and native suite with

```sh
python3 scripts/check-crates-aeneas.py --format elf /path/to/aeneas atomic-write
cargo test --locked -p bald-atomic-write
```

### ALT2 cancellation and token accounting

Each successful read transfers one byte to the client. On orderly shutdown
every byte must go back exactly once, including a read that finishes after
cancellation. Equal bytes count separately. The [transfer code](../crates/bald-jobserver-tokens/src/lib.rs)
is shared by the client and the checks below.

- [TokenStream](../verification/aeneas/TokenStream.lean) proves for any number
  of held bytes, any idle count and any late reads that the idle batch and the
  final drain are exactly the bytes read. The sender offers each byte in
  order. After an interrupted or blocked write it waits once and offers the
  same byte again. A permanent error drops that byte alone. The theorem holds for
  any writer, as long as the run ends.
- The [Loom tests](../crates/bald-jobserver-tokens/tests/loom.rs) use a byte
  queue and a gate with one lease. Loom 0.7.3 explored 14 executions
  racing a blocking read against shutdown, including one read after the
  signal. In 1,398 executions racing an idle return against new demand
  and shutdown, the worker reacquired the returned byte 188 times.
  Each execution checked the gate count, write count and final bytes.
  Both searches used at most three threads and no preemption, time or
  permutation cutoff.
- The [native test](../crates/bald-jobserver-unix/src/lib.rs#L570) leased
  260 bytes including duplicates, returned and reacquired batches of
  1, 17, 129 and 260, then cancelled with a request pending. This passed
  with both an anonymous pipe and a FIFO. It and the competing-process
  test each passed 50 consecutive runs on Linux x86-64.

The Lean proof rejects dropping a late read, splitting the wrong idle batch,
changing a byte and skipping a blocked write. In isolated copies, Loom caught
opening the gate before joining the helper, dropping a late read, skipping
an idle return, duplicating the final return and allowing a worker to
read after shutdown.

The checks assume valid idle counts, a helper that can finish and writes
that eventually succeed. Permanent I/O errors, abrupt process death,
scheduler fairness and macOS signal delivery remain outside this evidence.
Reproduce the checks on Linux x86-64 with

```sh
python3 scripts/check-crates-aeneas.py /path/to/aeneas jobserver-tokens
cargo test --locked -p bald-jobserver-unix -p bald-jobserver-tokens -- --nocapture
```

### ALT3 local and isolated plugin hosts

The two hosts disagreed on archive members offered only for inspection.
The isolated host treated them as used, so the v2 test plugin exposed
symbols that the local host suppressed. The batch now carries a use flag
per input. [Archive selection](../crates/bald-link-lto/src/lib.rs#L162)
looks up the flag by the original input position even in public index order.

A failed first claim followed by a 2 MiB request also reproduced a broken
pipe in place of the plugin diagnostic. The [worker](../crates/bald-lto-session-wire/src/lib.rs#L63)
now consumes the remaining frames without calling the plugin again.
The [Lean proof](../verification/aeneas/SessionDrain.lean) covers a batch of
any length. Frames are claimed in order up to the first refusal, every later
frame is still read, and the result is the first refusal unless reading fails.
Stopping early and continuing to claim each break it.
Native wire tests check frame boundaries, every
truncated prefix of a three-input batch and an invalid use flag.

The [host comparison](../crates/bald-lto-index/tests/plugin_hosts.rs)
passed 30 consecutive runs on Linux x86-64 with LLVM 18.1.8.

- The [independent GNU ABI probe](../crates/bald-lto-index/tests/probe/mod.rs)
  exercises both hosts even without LLVMgold. It checks mixed probe and
  used members, handles across batches, symbol attributes including a
  size above 4 GiB, COMDAT keys, repeated libraries, search paths, typed
  load failures, claim and finish errors, and descriptor counts.
- LLVMgold receives a strong definition, an unclaimed input, a hidden
  weak definition in a COMDAT and a module with no exports. The hosts
  must agree byte for byte, remove generated files on cleanup and
  produce objects that link and return the expected values. A worker
  exit during `disable-output` must be reported and leave the session closed.

Separate mutations of the single and batched use flags, symbol size,
COMDAT keys, library list and cleanup each failed the native comparison.
The proof starts from decoded frames. Plugin execution,
process lifetime and transport errors still require integration tests.
The C probe needs `cc`. The LLVM portion also needs `llvm-config`,
`llvm-as` and `LLVMgold.so`. Reproduce with

```sh
scripts/check-crates-aeneas.py /path/to/aeneas lto-session-wire
cargo test --locked -p bald-lto-index -p bald-lto-session-wire -p bald-link-lto-generated
```

### ALT4 compressed debug streams

Both codecs use the same cache record decoder. Lean proves that it never
panics and returns some bytes exactly if the input is a record of them, for
any number of runs over any source shorter than half the address space.
References can overlap, repeat or appear in reverse order. A second theorem
shows that combining the Adler-32 checksums of two byte strings gives the
checksum of both together, by the RFC 1950 recurrence, for any lengths.
Seven mutations are rejected, including one that accepts a short result
and one that shifts the Adler sum.

The [decoder tests](../crates/bald-debug-compress/tests/levels.rs#L65)
check byte-identical compression with one and four workers for 12 edge
lengths and six seeded lengths. The zstd CLI checked 18 complete streams
and all 29 constituent frames. It rejected 87 cases of truncation,
damaged magic or damaged checksums, including damage inside a sequence
of frames. Python's zlib checked 72 streams at levels 0, 1, 6 and 9.
The strict reader rejected 288 truncated, corrupted or trailing-data cases.
In isolated builds, reversing the frames or dropping all but the first
failed at 262,145 input bytes. Flipping the final Adler-32 sum failed
the independent zlib check.

These tests require both tools for full coverage and skip the respective
decoder if absent. Codec interoperability relies on testing.

```sh
scripts/check-crates-aeneas.py /path/to/aeneas debug-compress
cargo test --locked -p bald-debug-compress -- --nocapture
```

### ALT5 worker selection

[Lean](aeneas.md#small-crates-from-one-catalog) proves the shipped routing policy
for any capacity, input count below `usize::MAX`, optional byte estimate
and expanded work. `automatic` gives admission, both widths and the late
16-worker decision. `single`, `refinement` and `explicit` keep the SMT
cap, the single-pool fallback, refinement and explicit wide routes within
budget. Five mutations are rejected, covering the minimum capacity, the
late expansion boundary, the refinement budget, the explicit transition
and the two-file lane.

The [release measurements](BENCHMARKS.md#automatic-workers-with-warm-and-evicted-inputs)
compare automatic selection with five explicit limits at two CPU
affinities. A four-CPU quota limits the automatic measurements to the
fallback. Explicit oversubscription cannot establish the performance of
a 12- or 16-worker route on a larger host. The policy is unchanged.

```sh
scripts/check-crates-aeneas.py /path/to/aeneas pool-policy
cargo test --locked -p bald-pool-policy
cargo test --locked -p bald-test-support-python --test tooling cold_inputs -- --ignored --test-threads=1
```

### ALT6 worker wakeups under Loom

The [Loom tests](../crates/bald-output-populate/src/control/loom_model.rs)
build the [production controller](../crates/bald-output-populate/src/control.rs)
under `cfg(loom)`, which swaps in Loom atomics and a
[wrapper](../crates/bald-output-populate/src/loom_sync.rs) giving Loom's mutex
and condition variable `bald_par`'s closure interface. The wrapper rechecks the
predicate after reacquiring the lock. `scripts/test-all.sh` runs them on Linux
x86-64. To see the counts for each scenario, run

```sh
CARGO_TARGET_DIR=target/loom RUSTFLAGS="--cfg loom" cargo test --locked -p bald-output-populate --lib -- --nocapture
```

With Loom 0.7.3 on top of `6eabffa032`, eight scenarios completed 44,007
executions. Each requires witnesses with zero, one and two waits. The
search uses at most three threads with no preemption, duration or
permutation cutoff. The tests check the witnesses independently of the execution count.

- Two workers race one signal at the start gate (resume or stop), at
  the byte limit (settle or stop) or at the file end (request growth).
  Both must return with the right state. File extension waits until both
  have joined so its second signal cannot hide a missed wake.
- A reused page bypasses a hold. A fresh worker can wake on a range
  update, find the hold still in place and sleep again until settlement.
- After resume, the preparing thread can start a worker while the layout
  thread advances the limit or stops preparation. Both gates can block
  in one execution.

In separate copies of the same tree, waking one waiter, dropping the
notification lock, skipping the growth notification and replacing
`fetch_max` with `fetch_min` in `reach` each caused a Loom deadlock.
Ignoring the fast hold failed the fresh worker's release assertion.

Loom models the controller's synchronization. It does not establish OS
scheduler fairness, filesystem behavior, Rayon scheduling, arbitrary
worker counts or all hardware memory reorderings. The native tests above
still exercise the platform primitives.

## Additional initialization sites

| ID | Tier | State | Production code | Lean evidence | Claim and completion test |
| --- | --- | --- | --- | --- | --- |
| INIT1 | S | Partial | [parallel-write::in_ordinal_order](../crates/bald-parallel-write/src/lib.rs#L389) | [validate_exact](../verification/aeneas/OrdinalRanks.lean#L346) · [every_slot_once](../verification/aeneas/OrdinalRanks.lean#L420) | Carry rank arithmetic through the actual marking and writing passes. Two parts spanning the 64-bit boundary must produce serial ordinal order with no holes. Check that duplicates and padding ordinals cannot reach publication. |
| INIT2 | S | Open | [parallel-write::append_runs](../crates/bald-parallel-write/src/lib.rs#L503) | — | Three runs, including an empty run, and a nonempty prefix. Check each run length against successive offsets and verify that the concatenation preserves the prefix. Force the parallel planning path with a reduced threshold. |
| INIT3 | S | Partial | [bucket-sort::serial_ranges](../crates/bald-bucket-sort/src/lib.rs#L46) | [sort_ok](../verification/aeneas/SortedItems.lean#L273) | Proved for any items: every slot is filled before the vector is read, and the result is a sorted permutation. Still open: replay a fault of the final cursor guard. |
| INIT4 | S | Partial | [bucket-sort::scatter](../crates/bald-bucket-sort/src/lib.rs#L349) | [scatter_ok](../verification/aeneas/SortScatter.lean#L274) · [scatter_exact](../verification/aeneas/ScatterSlots.lean#L414) | Proved for any number of chunks, items and buckets. Assumed: after the join, memory holds what each thread wrote. |
| INIT5 | S | Open | [dso-definitions::finish](../crates/bald-dso-definitions/src/lib.rs#L217) | — | Three lists including an empty middle list. Check exact partition of the two output arrays and row-wise key to symbol association under arbitrary part completion order. |
| INIT6 | S | Lean | [eh-frame-collect::collect_parallel](../crates/bald-eh-frame-collect/src/parallel.rs#L172) | [gathered](../verification/aeneas/FrameParallel.lean#L591) | The proof covers any number of input sections: the result has every record of the serial collector, in its order and at its place. The function has no unsafe code. `bald_parallel_write::runs::collect`, which has none either, leaves the memory to Rayon. It panics if a section has the wrong number of records. |
| INIT7 | S | Partial | [elf-replace-index::named](../crates/bald-elf-replace-index/src/lib.rs#L73) | [key_order](../verification/aeneas/LinkClosureRefines.lean#L61) · [exact_matching](../verification/aeneas/LinkClosureRefines.lean#L229) · [recorded](../verification/aeneas/IndexRows.lean#L351) | Check construction before lookup. Two tables with duplicate hashes and one empty table must initialize every slot with the correct owner and row before sorting. Compare the multiset to the input. |
| INIT8 | S | Partial | [elf-replace-symtab::rewrite](../crates/bald-elf-replace-symtab/src/lib.rs#L157) | [located](../verification/aeneas/DefinitionRows.lean#L78) · [rows_exact](../verification/aeneas/DefinitionRows.lean#L164) | For three shares with deletions and a winner change, compare every retained symbol position with serial filtering. Verify there is no gap or double write when a share becomes empty. |
| INIT9 | S | Lean | [input-cache-io::read_candidate_bytes](../crates/bald-input-cache-io/src/read_candidate.rs#L3) | [read_exact](../verification/aeneas/ExactRead.lean#L108) | For any number of short reads and interruptions, only a complete read returns the bytes, in order. Early EOF, another error and too many bytes return nothing. The proof takes from rustix that a read appends exactly the bytes it counts. Retain OS integration tests. |
| INIT10 | S | Open | [layout-assign-symbols::collect_global_records](../crates/bald-layout-assign-symbols/src/lib.rs#L33) | — | Check an optional record for each of four globals in two chunks. Include discarded symbols and a worker reporting an error. Each run must yield one option per global, including on error, and a worker error must prevent publication. |
| INIT11 | S | Open | [layout-bin-merge-dedup::dedup_frags](../crates/bald-layout-bin-merge-dedup/src/lib.rs#L675) | — | Use two representative scans, one alias and two shards. Track writes to representative results before expansion and compare the expanded offsets to serial deduplication. Include a collision with distinct strings. |
| INIT12 | S | Open | [layout-bin-merge-grouped::scan](../crates/bald-layout-bin-merge-grouped/src/lib.rs#L129) | — | Check both scan and dedup for three groups and two shards. Each source fragment must have exactly one metadata row, then exactly one result from its assigned shard. Require a skipped or empty group to preserve the next group's base. |
| INIT13 | S | Open | [layout-dyn-info::build_large](../crates/bald-layout-dyn-info/src/dynsym.rs#L163) | — | Four names including an empty and repeated string. Reduce the large-table threshold. Every hash row and appended string byte must have one writer. Compare offsets, terminators and hash identities to a serial builder. |
| INIT14 | S | Open | [layout-merge-types::build_bucket](../crates/bald-layout-merge-types/src/lib.rs#L818) | — | Exercise both bucket representations with scaled strides. Compare every lookup bound with a sorted list of four fragments, including an empty bucket, a long gap and the final partial bucket. Track fine and coarse initialization separately. |
| INIT15 | S | Lean | [output-apply-merge::install](../crates/bald-output-apply-merge/src/lib.rs#L272) | [resolve_exact](../verification/aeneas/MergeLookup.lean#L214) | For any sections, symbols and offsets, a lookup from any state of the prepared or the ordinary cache gives the address that the section's own fragment map gives, so collisions and repeated keys do not matter. The lazy callback of RISC-V uses the ordinary cache through a `RefCell`, which is outside the proof. |
| INIT16 | S | Lean | [output-build::build_jobs_with_coverage](../crates/bald-output-build/src/lib.rs#L133) | [scattered](../verification/aeneas/JobSlots.lean#L207) · [schedule_is_the_serial_order](../verification/aeneas/JobSchedule.lean#L400) | For any files, output sections and split of the files into chunks, every copy with bytes lands in the slot where a serial walk over the sections and then the files has it, and the spans are consecutive in file order. The proof composes the stages in the order in which `build_jobs_in` calls them. The parallel calls and the unchecked writes into the slots are outside it. |
| INIT17 | S | Open | [output-reloc-order::partition](../crates/bald-output-reloc-order/src/lib.rs#L141) | — | Check the count-to-scatter handoff with two chunks and different categories, including an empty category. Require initialized output before conversion and stable input order within each category. Include a short last chunk and the already-sorted bypass. |
| INIT18 | S | Open | [pdb-msf::stream_reserving](../crates/bald-pdb-msf/src/msf.rs#L629) | — | Two short page runs, a partial last page and nonzero reserve. Compare both copy paths against concatenation clipped to the declared size. Require complete writes to the exposed prefix and no reads of spare bytes. |
| INIT19 | S | Open | [pdb-type-giant::parse](../crates/bald-pdb-type-giant/src/lib.rs#L15) | — | Use two scaled chunks containing three records of different lengths. Check count, split and fill against a serial walk. Include PCH diversion and malformed framing. Only complete chunks may become typed records. |
| INIT20 | S | Open | [pdb-type-parallel::parse](../crates/bald-pdb-type-parallel/src/lib.rs#L93) | — | Two source buffers and a server reference. Force successful, fallback and failing parse outcomes under either completion order. Collect every outcome in source order. The first error must take precedence over fallback. |
| INIT21 | S | Open | [pe-icf-candidates::build](../crates/bald-pe-icf-candidates/src/lib.rs#L16) | — | Use two objects with retained and excluded sections. Compare candidate indices and node ownership with a serial construction, including an empty object. |
| INIT22 | S | Open | [pe-icf-targets::resolve](../crates/bald-pe-icf-targets/src/lib.rs#L141) | — | With two candidate sections and three references, check the planned and emitted target counts agree and every initialized target has the expected source and ordinal. Include a singleton class that needs no target slots and mixed section and candidate targets. |
| INIT23 | S | Open | [reloc-scan::seen_or_insert](../crates/bald-reloc-scan/src/import_filter.rs#L21) | — | Trace enablement through two competing keys sharing a direct-mapped slot. Require initialization before any enabled read and forbid a false hit suppressing a first demand. Include zero and the maximum global ID. The all-ones empty marker is outside the packed domain. |
| INIT24 | S | Partial | [resolve-shards::resolve_mid_exclusions](../crates/bald-resolve-shards/src/lib.rs#L304) | [observe_exact](../verification/aeneas/ReferenceState.lean#L44) · [references_exact](../verification/aeneas/ReferenceState.lean#L120) | Two nonempty shards separated by an empty shard. Check prefix offsets and complete global initialization before exclusions are applied. Compare each local-to-global mapping to the concatenated serial table. |
| INIT25 | S | Open | [symbol-insertion::plan](../crates/bald-symbol-insertion/src/lib.rs#L47) | — | Three parts with one empty and one repeated name. Key and entry writes must be paired at every published slot. Check insertion order against command order across a part boundary. |
| INIT26 | S | Open | [symbol-insertion-names::materialize](../crates/bald-symbol-insertion-names/src/deferred.rs#L95) | — | Compare deferred and eager name materialization after two batches with a nonempty prefix. Check the same names in the same order with exactly one write to each new slot, including a filtered symbol. |
| INIT27 | S | Open | [veneer-bins::new](../crates/bald-veneer-bins/src/lib.rs#L214) | — | Two outputs and four call sites with filtering. Require exactly one initialized row per kept site, no other rows and a correct final bin sentinel. Compare against a serial histogram. |
| INIT28 | S | Open | [version-script-lex::parse](../crates/bald-version-script-lex/src/export_list.rs#L71) | — | Force two lexer runs with a delimiter at the split. Compare symbol slices to a serial export-list scan. Malformed trailing input must discard the entire result without publishing placeholders or partial runs. |
