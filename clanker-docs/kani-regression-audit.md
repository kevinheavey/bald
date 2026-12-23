# What the linker proofs caught in 100 historical fixes

The WebAssembly cases X83–X85, X95–X96 and X145 now run in
[Lean](aeneas.md#webassembly-sections-and-memory-layout). The original
Kani results below describe the historical checks.

The Kani suite at [e838ba59dc](https://github.com/kevinheavey/bald/commit/e838ba59dcddf34fc9e2a62528884c66c9b95c7e)
caught the selected fault in **10 of 100** cases. In 29 more, a related
proof left out the relevant input, transition or observation. For 60 we
found no applicable proof. One cache had already been removed.

After the follow-up proofs, **96 of these same 100 faults** have direct
counterexamples in the current implementation. That includes the original
ten and 86 distinct follow-up fixes. The last direct catch, bc8e614b99,
checks how MinGW splits excluded names. A colon inside a name is a
separator under GNU ld and part of the name under LLD.

The other four entries now have explicit outcomes. Two [historical
Mach-O replays](#historical-mach-o-replays) catch the original bugs on
the parent commits, but the cache or transition involved has since
disappeared. Two [corrections](#corrections-to-the-original-sample)
explain why the page-size and map-file entries cannot support the
original claims. Neither group contributes to the 96.

The [generality review](kani-generality.md) assesses the input bounds and
observations behind each catch and tests fresh faults in the same operations.

Several misses occurred between stages. For example, the old COFF proof
checked whether an entry fit in a sorted run. A section with two dollar
signs could still enter the wrong run. The new proof starts from the
names and checks placement against an independent whole-name ordering
rule. Restoring the last-separator bug now fails that check.

## How the sample was selected

We walked the first 767 entries of `git log --no-merges 595311ce9c` in
order, inspecting production diffs and nearby proofs. We kept one
representative effect per fixing commit, including diagnostics, driver
compatibility and incremental linking. We skipped new features,
performance-only changes, pure refactors, test and validation changes,
and the reverted optimization 31a905b68e. A change to production
behavior counted even when bundled with proofs. Selection and the search
for applicable harnesses involved judgment. Each row links to the fix so
the choice can be checked.

This is a retrospective sample of known fixes. Some proofs were added in
the same commit as the fix or later. The numbers measure demonstrated
sensitivity at the frozen revision. They cannot estimate what share of
future bugs will be prevented, how much of the repository is verified,
or whether an entire multi-part fix is covered.

## What counts as a catch

We ran the relevant Kani 0.68.0 harness on the frozen source, restored
one old decision or its equivalent in the current implementation, then
required failure at the predicted assertion or arithmetic operation.
We excluded compile errors, unwind failures and failures at unrelated
sites. Some older harnesses have no explicit coverage goals. For those
we checked that the relevant assertions were reached. We classified
partial matches and gaps by reading the code. We did not try every
possible mutant.

The following recipes supplement the [mutation catalog](../scripts/kani-mutations.tsv)
and [composition catalog](../scripts/kani-compositions.tsv). Each edit is
independent. Use `cargo kani -Z stubbing -p PACKAGE --harness NAME` on a
clean copy of the frozen revision and again with that change. Select
`--tests` for the automatic image base and X19. The catalog
runner selects the appropriate target for its own cases.

The [Mach-O stub proof](../verification/aeneas/MachoStubReach.lean) covers
the encoder directly. For arm64 and x86-64 it states exactly which slots are
refused. The public wrapper formats diagnostics and has native tests for both
outcomes.

| Fix | Harness or catalog entry | Fault restored |
| --- | --- | --- |
| 9aae0f2051 | `StubDispatcher` in the [Lean mutations](../scripts/crates-aeneas-macho-mutations.tsv) | Add eight to the dispatcher PC without wrapping |
| fae925fcf2 | `DrainStop` in the [Lean mutations](../scripts/crates-aeneas-mutations.tsv) | Stop reading at the first failed claim |
| 50faaf81b1 | `StubPages` and `StubDelta` in the [Lean mutations](../scripts/crates-aeneas-macho-mutations.tsv) | Convert addresses to signed integers before subtracting them |
| 9680acd6bd | `automatic_bases_fit_their_field_for_any_start` | Remove the low 32-bit mask on i386 |
| 2564c840a7 | `BracketInnerLib` in the [Lean mutations](../scripts/crates-aeneas-mutations.tsv) | Allocate an ordinal for GNU `StartLib` inside an existing group |
| 3cfb355188 | [holds_exact](../verification/aeneas/RecordedUses.lean) | Consider only the current edits when deciding whether a name is still wanted |
| 260df97560 | `backward_branch_survives_group_insertion` | Return after the first scan regardless of the group's own bytes exceeding slack. This differs from the separate X19 mutation |
| 0d301371cf | `PE2.direct` | Suppress direct routing when a thunk is reserved |
| bf9fbee8c1 | `growth_preserves_start_kind_and_overflow_index_or_declines` | Allow shifted index 32767 |
| ec80ae877f | `three_claims_preserve_the_exact_disjoint_set` | Use saturating addition for the exclusive end of a Wasm reservation |

## What changed after the freeze

The new [composition proofs](kani-compositions.md#properties-from-historical-fixes)
use symbolic inputs. Each historical fix supplied a fault to replay
and an expected assertion failure. All bounds below are part of the result.

| Fix | Prior finding | New observation |
| --- | --- | --- |
| 601cbce8a1 | Gap | X37–X38 check the load cursor and the next data offset across TLS NOBITS, including a hole from alignment |
| 4ab99baeb1 | Partial | X39–X41 classify legacy sites, check adjacent bytes after rewriting and carry the scan decision through bounded layout drift |
| 559efca463 | Partial | X44 checks that two symbolic file expansions give the same stored arguments as a fresh pass under the final quoting policy |
| c0e4723029 | Partial | X46–X47 compare placement to whole-name ordering and recover every byte after the first separator |
| b2a5fe632e | Partial | X45 checks progress and the committed bytes of a short-page write. This is a related fault injection at the copy boundary. The public transition now rejects unaligned limits |
| 51df698201 | Partial | The [walk proof](../verification/aeneas/BrokenChain.lean) rejects removing the search through other unchanged objects. A surviving call then fails to keep its target live |
| 9e2f8c0545 | Partial | The X49 mutation forgets the last shortened call. Alignment refuses a layout it could have repaired |
| bb6c12a072 | Partial | The X50 mutation trusts the small pre-growth span. The planner discards a branch that will need a thunk |
| e124118346 | Partial | The X51 mutation considers only pending references. A strong undefined signature then fails to extract its provider |
| 44a4dcba35 | Partial | The X52 mutation restores acceptance of the reserved module stream index and fails at the constructor boundary |
| 0c0fa26a97 | Partial | The [X74](relr-proof.md) mutation restores unconditional acceptance when the packed table is missing. The first packable record then fails the fallback assertion |
| 1393a09bd8 | Partial | X83–X85 catch excess bits in the tenth ULEB byte and names that use bytes from the following section. Both original functions also failed when restored together |
| cc979b76ad | Gap | X86–X87 check placement from a GNU LOAD's AT address through the first file-backed section and header mapping. Omitting the header prefix changes both its load address and its file offset |
| 9e257cdf3a | Gap | X88–X89 restore the old i386 GOT branch relaxation for fixed targets. The branch then reaches the wrong address under a nonzero load bias |
| 8ec5154624 | Gap | The [FramePair](../verification/aeneas/FramePair.lean) proof rejects admission of a split section count exceeding 24 bits and any wrong bit in the emitted Mach-O frame relocations |
| a61b38dd22 | Partial | X92–X93 catch the reader rejecting valid GNU v4 records and the rewriter treating the two layout bytes as alignment factors |
| 451cbb9252 | Gap | X95–X96 catch placing the PIC stack after data and omitting heap alignment when only a reference requests it |
| 5a250810ee | Gap | X97 detects a merged intermediate boundary taking the reserved slot for LLD's final CANTUNWIND row |
| 5525da65ed | Partial | X98 catches empty SFrame sections reaching the planner. X99, now the [SframeRetired](../verification/aeneas/SframeRetired.lean) proof, checks that only the sections consumed by a successful plan are dropped |
| 146c135559 | Partial | X101 detects the old unaligned Mach-O string table after both indirect symbols and a caller-supplied reservation |
| 91d7ea35ce | Gap | [PePadding](../verification/aeneas/PePadding.lean) and [PeFunctionPadding](../verification/aeneas/PeFunctionPadding.lean) catch the explicit maximum PE function padding count collapsing to the default at parse time or when the driver selects the amount |
| e32095b596 | Partial | A native test catches a temporary guard changing attributes on a source name that may have been reused after rename |
| 2469b071d4 | Gap | X107 catches a second removal after rollback when the failed link used a redirected output |
| cd85b67fd4 | Gap | X108 detects eager Wasm symbol lookups on type indices that may exceed the symbol count |
| 99ac99dbfc | Gap | X109 catches aligning the lazy GOT header to the LOAD page instead of the smaller protection page |
| 0d7a6dfbf4 | Gap | X110 checks identity and content before copying or moving a predecessor |
| 418de39cda | Gap | X111 catches rollback of modified bytes even when metadata and change time match |
| 615b1e9e73 | Gap | X112 detects stale TLS section alignments in encoded ELF headers after placement |
| f55c37a1f0 | Gap | X113 detects reserved growth bytes published as Mach-O section contents |
| 0c7bf76617 | Gap | [PeDefinitions](../verification/aeneas/PeDefinitions.lean) catches dropping explicit SECTIONS directives under GNU defaults |
| 92c0e6498b | Gap | X115 detects a PE SECTION sentinel counting the relocation section twice |
| 5f974a8855 | Gap | X116 detects GNU garbage collection losing an ordinary object definition requested with `-u` |
| 1e58cda0e2 | Partial | X117 detects loss of the LLVMgold index list option for a regular partition |
| a780a759ca | Gap | X118 detects assembly output renamed using dense ordinals despite gaps in LLVM task IDs |
| deb69eaf69 | Gap | X119 detects a Wasm definition moving twice when new and old positions coincide |
| 009ce8d0cf | Gap | X120 detects a mismatched memory width accepted during a lazy Wasm member scan |
| 8d9e175e04 | Gap | X121 catches Gold sending a separate `-R` file operand to the runtime search path |
| b4938e5a51 | Gap | X122, now the [SectionAssert](../verification/aeneas/SectionAssert.lean) proof, catches a GNU section ASSERT that adds the section base to the location counter twice |
| 415742323c | Gap | X123 catches growth of a Mach-O unwind table beyond its advertised size |
| 3e0677519c | Gap | X124 detects a missing Natvis dependency note when hashing the file failed |
| af3803d1dc | Gap | X125 detects a DSO reference keeping a hidden GNU IR definition externally visible |
| 204637fdff | Partial | X139 detects TLS placement consuming the ordinary data or GOT prefix |
| 757477fe0b | Gap | X140 catches omitting a requested AArch64 stack note when there are no property inputs |
| 7adb344a53 | Gap | X141 catches replacing a nonempty file with an unrecognized cache header |
| aaf3afc8b1 | Gap | X142 detects certifying a replacement output after capture failed |
| d3ba2d0eeb | Gap | X143 detects a declined ELF patch retaining the slot needed by a full link |
| ac71722d58 | Gap | X144 distinguishes malformed native option names from invalid bytes in recognized option values |
| 932e602bf8 | Gap | X145 detects a Wasm patch outgrowing the published data end |
| 6170eee70f | Gap | X146 rejects a re-dated PDB with a matching association but an unrelated timestamp |
| 7f22ffe380 | Gap | X147 catches losing cached warnings after successful structural ELF placement |
| fdcd5bc406 | Gap | X148 detects an LLVM descriptor returning different bytes on a same-length rewrite |
| 91a96229ab | Partial | X149 detects loss of encounter order when Wasm extraction interrupts a file twice |
| ce64544f58 | Gap | X150 distinguishes a discarded definition from absolute zero when GNU DEFINED sees a later input |
| eb7c7c6a31 | Partial | X151 detects a stripped function contributing a Mach-O unwind record at image base zero |
| c0eb7831db | Gap | X152 detects double publication or retirement of a PE auto-import alias |
| 9bfb7ae396 | Gap | X153 detects a missing PDB public when an alias gains or regains a caller |
| 6473879e17 | Gap | X154 catches using a stale global classification when LLD strips a symbol suffix |
| aa61fc1b5b | Gap | X155 detects an extra Unix link to a PDB even after the change time invalidates its proof |
| 07b260d335 | Gap | X156 catches closing unrelated Windows worker handles after an explicit inheritance list |
| 310e7f6421 | Gap | X157 detects skipping the shared compiler PDB growth check when no object changed |
| 1929b27fac | Gap | X158 catches forwarding an orphan Mach-O N_FUN size after its function was dropped |
| d1d8a0b027 | Gap | X159–X160 catch RELRO and empty LOAD mappings changing neighboring pages |
| bf18dea97b | Partial | X161 detects reusing stale global classifications after inserting a default version |
| 591f17ebf3 | Gap | X162–X163 catch displaced LLD label lookups and unchecked GNU low additions in RISC-V relocation pairs |
| 6024cd022b | Partial | X164 catches metadata sweeping before frame pruning, which can retain debug data with no live owner |
| 296ba9c217 | Gap | X165 catches target inference rejecting a lazy archive despite an available relocatable header |
| 2bb7ab6c79 | Gap | X166 catches reloading an already defined import slot after resolving a bare reference |
| 926e8e7f17 | Gap | X167 catches accepting moved writable storage outside an original range observed by a shared library |
| 704fcfb751 | Partial | X168 catches retaining a stale or missing owner instead of electing the selected definition |
| 279d6e59e7 | Gap | X169 catches stopping GNU script input search at an incompatible file |
| fdba56ef81 | Gap | X170 catches merging local functions with the same name in distinct Wasm units |
| 738e631dce | Partial | X184 catches a rescued intermediate section losing its live descendants |
| 8d69f90451 | Partial | X185 catches lazy ELF copies overwriting applied CREL fields |
| 6add2910f7 | Partial | X186 catches forwarding a cache option or its separate operand into a reproduction |
| 19237d6443 | Gap | X187 catches replay losing the effective layout when the default changes |
| e9a3e5464f | Gap | X188 catches losing the terminal provider's function flag when emitting an alias public |
| b8bef15256 | Gap | X189 catches accepting conflicting execution levels across equivalent manifest namespaces |
| 768197a7c7 | Gap | X190 catches dropping saved GNU hidden call counts after an initially empty edit |
| 1e2bd57db1 | Gap | X191 catches looking up Mach-O section bounds under the original name after routing |
| 62b57e6568 | Partial | X192 catches losing private PE code ordering during re-placement |
| 71b39efdf4 | Partial | X193 catches a growing contribution moving beyond its upper suffix marker |
| 9ae53db816 | Gap | X194 catches GNU import libraries defining a shared external terminator |
| d0f5d44ed6 | Gap | X195 catches an empty GNU NOBITS section creating an extra load group |
| 11362691e1 | Partial | X196 catches an explicit Wasm table displacing the implicit call target at index zero |
| cfa78535b3 | Gap | X197 catches stale debug ranges when an unchanged object regains a live section |
| 9f55df78a7 | Partial | X198 catches dropping an unchanged caller when a rebuilt archive is absent from the link list |
| bc8e614b99 | Gap | [PeExclusions](../verification/aeneas/PeExclusions.lean) catches splitting MinGW LLD names at colons for operands of any length |

The direct replays above caught restored historical decisions.
X52 tests admission because the current type cannot hold the nil index.
The catalog maps that input to 65534, which makes the admission check
fail. Restoring raw 16-bit storage with unconditional acceptance in a
separate run failed the same assertion.

X45 caught an accepted short copy and a refused copy that changed
bytes. We count that defensive check separately from the direct replays.
X38 also covers an earlier load-address fix outside the window.
X42–X43 cover ARMv7 interworking from the second parent of merge
32c8bf9b57, which falls outside the non-merge selection. The tables
below retain the original classifications.

The [parent of 0468bf304b](https://github.com/kevinheavey/bald/blob/0f7a71cff0f90ef3779c59445b5b92c001b3dfd9/crates/bald-layout-script-segments/src/lib.rs#L113-L118)
already rejected zero and non-power-of-two page sizes. Removing that
guard would introduce a new fault. We kept the original denominator and
gave this entry no credit in the follow-up count.

The linker's reference behavior also changed for GNU map files.
[6a16661ad6](https://github.com/kevinheavey/bald/commit/6a16661ad629efdbbac5ef108188c89fc5fe9f40)
reverted eb1d81b96e to follow binutils 2.44. The frozen sample retains
that entry, but we give no credit for enforcing the superseded behavior.

## Historical Mach-O replays

> **Deleted (2026-12-19):** the replay runner and both probes compiled
> extracted production Rust through `include!` and were removed with the
> other include-based Kani proofs. They remain in the history before that date.

Two earlier implementations can be checked directly by extracting their
production Rust from Git. Both proofs pass on the fixed revision and fail
on its first parent. Neither result adds a direct catch to the current
tree. Run `python3 verification/macho_replay.py` with Kani 0.68.0 in a
clone containing both commits and their parents. The runner builds
temporary crates without changing the checkout.

* 35a51f4951 checks the removed
  plan cache. One section has arbitrary representable content and reserve.
  Saving and applying the section must preserve the allocation, private
  tail and visible header size while retaining the new input part. Names
  are interned and storage transports every saved field unchanged. The
  parent reports the reserved bytes as visible content. The current
  [X212](kani-compositions.md#revisiting-the-final-five-entries) checks
  incremental placement through the header repair instead.
* b2a5fe632e uses the former
  limit change, write path, chunk scheduler and partial copy. The model
  supplies one resident page of one to four bytes. The request stays
  within its four-byte physical page and starts at or before the end of
  the resident prefix. The proof checks refusal or completion, progress
  and every resulting byte. The parent requests the same page again
  when the first copy cannot consume the chunk. The assertion fires on
  that second visit, before an infinite retry could exhaust the unwind
  bound. [X211](kani-compositions.md#revisiting-the-final-five-entries)
  separately checks today's handoff, which rejects an unaligned limit.

## Corrections to the original sample

[X209](kani-compositions.md#revisiting-the-final-five-entries) and
[MapDispatch](../verification/aeneas/MapDispatch.lean) verify the current
page-size and map-output policies. Accepting invalid
page sizes would introduce a new bug. Treating GNU map-file failures as
nonfatal would reinstate behavior superseded by the reference linker.
Neither is the selected historical fault.

## Caught (10)

| Fix | Selected behavior | Frozen evidence |
| --- | --- | --- |
| [94cf1b104a](https://github.com/kevinheavey/bald/commit/94cf1b104a906dc75d2b00af97b60aefe865c007) | The ObjC dispatcher page instruction uses a wrapping PC and reaches every encodable aligned slot | Restoring unchecked addition of eight to the dispatch PC trips integer overflow in `write_objc_stub` |
| [55b2e45665](https://github.com/kevinheavey/bald/commit/55b2e45665dfc3d43fb2a066de18ef898a18aaf6) | An LTO batch drains all frames after a failed claim and returns the first error without further callbacks | ALT3.drain stops reading after a failed claim. The consumed frame count is wrong for batches of up to four |
| [b826d52525](https://github.com/kevinheavey/bald/commit/b826d5252597e63c82bf1b9ca9a8c99ec2ad56a5) | Mach-O arm64 and `x86_64` stubs compute representable slot displacements across the signed address boundary without overflow | Signed subtraction overflows in the ARM64 and ObjC page calculations. The x86-64 displacement also overflows when adding six or subtracting |
| [20d5f84b3a](https://github.com/kevinheavey/bald/commit/20d5f84b3acd57800ce24aacd12bd02f25ec159d) | GNU i386 automatic image bases always fit the 32-bit ImageBase field | Dropping the final mask violates the PE32 upper bound for a symbolic start and an ASCII name up to three bytes |
| [9596c7523e](https://github.com/kevinheavey/bald/commit/9596c7523e3edb88e2e6bfd29dd22990c49a1b55) | Opening and closing a lazy library inside a GNU archive group preserves the outer rescan identity | Allocating a new ordinal on GNU StartLib inside a group breaks the next ordinal and the exhaustion decision |
| [09db418940](https://github.com/kevinheavey/bald/commit/09db418940d291f089593ba56141a6ab517738d8) | After a second edit a retained entry's prevailing weak call keeps the moved callee live | X17 omits retained demand. The weak callee has the wrong liveness after a second edit. The proof supplies the reachability verdict |
| [5fc9c55a82](https://github.com/kevinheavey/bald/commit/5fc9c55a827809d53f41d6b1a54463c2de805c94) | A backward branch that crosses its own thunk group must still reach after insertion and padding | X19 with the retry disabled misses a required veneer for a backward branch across its own group |
| [07dbb4ec44](https://github.com/kevinheavey/bald/commit/07dbb4ec44663f91f0328bf19d2c29861dea45e6) | An aligned reachable ARM64 target must use a direct branch even when a thunk is reserved | PE2.direct forces a reserved thunk even when the target fits. The selected instruction differs from the direct encoding |
| [8979ba8027](https://github.com/kevinheavey/bald/commit/8979ba8027bdcd79ec7a0812370a4848f896a968) | A shifted overflow index must never become the empty-page marker | Allowing index 32767 makes the encoded start indistinguishable from the empty marker. The acceptance check fails |
| [d04f7645f9](https://github.com/kevinheavey/bald/commit/d04f7645f972635880e741b296ff58b38677d734) | Reject every Wasm segment claim whose exclusive end overflows even for empty segments | Saturating the end admits an overflowing claim in a sequence of three |

## Partial (29)

| Fix | Selected behavior | Frozen evidence |
| --- | --- | --- |
| [26bca94341](https://github.com/kevinheavey/bald/commit/26bca94341e5af5e2c5e3561528638375e3f006d) | Legacy GOTPCREL loads never use immediate rewrites that could corrupt the preceding instruction | `reach_with_layout_and_emission_margins` checks legacy MOV but also admits impossible legacy ALU cases that fail on the fixed code |
| [e4e91a3cc9](https://github.com/kevinheavey/bald/commit/e4e91a3cc9f090fca4cc024dd5316d7eaad78e68) | After a rename the temporary guard must leave a reused source path untouched | ALT1 models disarming as clearing a flag so restoring `TempPath::keep` in the real callback escapes its check |
| [95be3b2e47](https://github.com/kevinheavey/bald/commit/95be3b2e47425e98edb763dabe23cfbd4376a74a) | A later response file selecting MSVC causes earlier files to be read again with Windows quoting even without LINK | DRV3 `nested_response_files_splice_tokens_in_place` checks expansion order without forcing a quoting change on a later file |
| [e4a7343b20](https://github.com/kevinheavey/bald/commit/e4a7343b20b83a987d2a08fd402de6a8060581f1) | When packing is required the first packable relocation forces a full link if no RELR table exists | X09 `removing_all_sites_retains_unpacked_rela` enters the table rewrite directly and skips the missing-table decision |
| [509d6b8842](https://github.com/kevinheavey/bald/commit/509d6b8842e194ff01a280e5061218b98a2eb0c3) | Resized TLS storage stays disjoint from the contiguous ordinary data and GOT prefix across patches | `aligned_tail_preserves_the_used_prefix` proves `Cursor::take_tail` but does not check that the TLS planner selects it |
| [b8f5d6f379](https://github.com/kevinheavey/bald/commit/b8f5d6f379470f003b1a5a2ae4d9856ccf4849cb) | Unchanged members of a rebuilt archive still count as users of definitions in changed objects | X17 checks retained caller demand but bypasses the `live_users` filter on changed archive paths |
| [c7c9c5e037](https://github.com/kevinheavey/bald/commit/c7c9c5e0370b344826481e2a57db64966a2550ea) | The Mach-O string pool starts on an eight-byte boundary after indirect symbols and reserved space | MAC1 `three_pieces_tile_the_suffix_or_decline` checks writes at supplied offsets without computing the string pool start |
| [d17a8d3347](https://github.com/kevinheavey/bald/commit/d17a8d33478888596ed7235830b89ca8b80e2e44) | Index-only LLVM output must retain the regular partition and list only ThinLTO jobs regardless of saved stages | `elf_preserves_index_list_operands_in_order_for_the_gold_plugin` omits LLVM output and mixed partitions |
| [4a8da70c94](https://github.com/kevinheavey/bald/commit/4a8da70c947e80ccd7a9a4d91c1a335dae523787) | A Wasm custom name and its length must fit their own section and reject overflowing ULEB lengths | `padded_data` bounds its count to two bytes and never checks `custom_name` or a tenth byte |
| [892e257dbe](https://github.com/kevinheavey/bald/commit/892e257dbe8355783550e16a92f1cf9e4d42b535) | Empty SFrame inputs must contribute nothing to the merged unwind table | `ordered_and_sparse_offsets` starts with three FDEs and skips input admission |
| [e765851042](https://github.com/kevinheavey/bald/commit/e765851042b07075614c03698915d43e74c9fda0) | An unchanged inter-object reference must keep a section live when an edit breaks its recorded parent chain | `a_relaid_entry_keeps_the_weak_call_to_the_moved_callee` supplies the rescue verdict and bypasses the search across unchanged objects |
| [78bc9b634b](https://github.com/kevinheavey/bald/commit/78bc9b634b24437455710c11ce401bd649d8d8bf) | When alignment needs more bytes than marked padding allows, restore the last eligible shortened RISC-V call | `padding_matches_surviving_bytes` detects insufficient padding but never restores a call or recomputes alignment |
| [992dca54d6](https://github.com/kevinheavey/bald/commit/992dca54d6c38689c3189e6ef93457f85eecad31) | GNU CIE version 4 decoding and rewriting must consume and validate both address fields before alignment factors | `mixed_formats_advance_to_the_terminator_or_fail_once` checks record boundaries without decoding CIE augmentations |
| [c1cd22d8e0](https://github.com/kevinheavey/bald/commit/c1cd22d8e0e50aa2990fc9f2257d891daefd7a53) | Inserting the default version must invalidate cached classifications for shifted version nodes | `exact_collisions_obey_list_precedence` builds one index and never reuses a cached classification after insertion |
| [29882e1de6](https://github.com/kevinheavey/bald/commit/29882e1de63aa7a4bbf3521aaf70e6d596f39d27) | ARM64 thunk planning must retain cross-section branches that incremental tail reserves could put out of range | `margin_covers_every_aligned_drift` checks a supplied margin and misses the early span shortcut in sites |
| [4a1269bdfe](https://github.com/kevinheavey/bald/commit/4a1269bdfe40f7e633bf4c43bdb5ff356c9514e4) | A Wasm function name left undefined by signature selection must still extract a later lazy provider | [choose_exact](../verification/aeneas/ProviderChoice.lean) checks provider order without signature variants |
| [cd48c4449b](https://github.com/kevinheavey/bald/commit/cd48c4449b8f0e8bdae1b229d135eeb611ce5ee1) | Reproducer response files must omit both separate and joined cache path options | `elf_capture_consumes_the_output_operand` checks option grouping but never inspects cache filtering or response bytes |
| [e0bc26a349](https://github.com/kevinheavey/bald/commit/e0bc26a349f67ce1803220669837c36c2312f1fa) | Dead functions named by symbols must contribute no compact unwind entry even at image base zero | `merged_entries_match_fresh_precedence_and_boundaries` receives resolved rows and never checks dead symbol placement |
| [0cb61f2535](https://github.com/kevinheavey/bald/commit/0cb61f25359d56a3ad7eaffb1bd785329eb21d1d) | A partial Wasm link must preserve implicit calls on table zero even when it also emits explicit table symbols | WAS2 `resolved_import_precedes_the_implicit_table` substitutes a symbol-less pin check and omits partial-link flags and PIC writes |
| [662722120d](https://github.com/kevinheavey/bald/commit/662722120da1c2132f50b40e2251b0d295c4e369) | Wasm COMDATs and signature variants must resolve in encounter order and discarded definitions retain their binding | [choose_exact](../verification/aeneas/ProviderChoice.lean) omits nested parse order and discarded symbol binding |
| [c861775b62](https://github.com/kevinheavey/bald/commit/c861775b62a0c8a70cdfa016d561983079c7338f) | COFF placement compares everything after the first dollar sign | `after_removal_fits_agrees_with_every_retained_contribution` uses a single separator |
| [ea4221eb86](https://github.com/kevinheavey/bald/commit/ea4221eb865734aa0e542d1070c4b03a92602f43) | A PDB module stream index cannot be the nil value 65535 | DBI file information proofs check names and counts without exercising `ModuleStreamIndex::new` |
| [eb3958b475](https://github.com/kevinheavey/bald/commit/eb3958b4757d63dcf6d0ccf27851c34b9c8ba2a5) | A short resident page must refuse an overlong chunk when the write limit grows | The write proofs use full pages at a fixed limit |
| [08d6f0a876](https://github.com/kevinheavey/bald/commit/08d6f0a87675589e3619546d3aafe32977048def) | Discard unrooted script frames before marking debug sections | GC closure checks do not observe the order of the frame sweep and debug marking |
| [66351526a3](https://github.com/kevinheavey/bald/commit/66351526a3a5204820b3af65c35775d0d7cb7d81) | Relocating growing COFF sections preserves order between lower and higher suffixes | The fits proof handles a run in isolation and omits the final placement across all namespaces |
| [caca613ff7](https://github.com/kevinheavey/bald/commit/caca613ff7c44af678b803439934a4395635d856) | Ordered private PE code contributions survive re-placement | Ordered row geometry alone cannot establish survival after reflow |
| [68283788d6](https://github.com/kevinheavey/bald/commit/68283788d672190b7dfd7c97d4342ba4e8eba53a) | Replace an absent ELF owner with a strong definition or the earliest selected weak provider | `CopyOwners.owner_exact` (Lean) covers `select_owner` but not elect ordering weak candidates |
| [6c57e443a3](https://github.com/kevinheavey/bald/commit/6c57e443a3ed0799d00e4e90229244866520b616) | Rescuing a section below a changed root must preserve its live descendants | `a_relaid_entry_keeps_the_weak_call_to_the_moved_callee` substitutes the rescue verdict and misses `Reach::walk` propagation |
| [462e3a84cc](https://github.com/kevinheavey/bald/commit/462e3a84ccdce1cfb4890de2b3cebc4b247d3f48) | Lazy ELF patches must preserve every supported CREL relocation field | CREL decoding proofs omit build collecting the preserved byte ranges |

## Gaps (60)

| Fix | Selected behavior | Frozen evidence |
| --- | --- | --- |
| [381d571e1d](https://github.com/kevinheavey/bald/commit/381d571e1dc0ea3cd2fd26f2d2d6956533b4e9b8) | Wasm import discovery resolves only symbol-bearing relocations even when the type table is larger | No proof observes whether a type index reaches symbol resolution |
| [b006e0002e](https://github.com/kevinheavey/bald/commit/b006e0002e853c8567b2008e27432ae15a825a1c) | A declined ELF replacement releases its staged output so a full link can reuse the transaction | No proof follows a required ledger failure through ProvisionalImage cleanup and fallback |
| [0510229b4c](https://github.com/kevinheavey/bald/commit/0510229b4c7d8d9847a06141eec3a4b76fa95c53) | Only a successful refresh may certify the output identity captured before release | No proof observes a failed capture followed by replacement of the output before teardown |
| [b6afc0fb94](https://github.com/kevinheavey/bald/commit/b6afc0fb9464fd93c5da7fe4b75f02f0dd8df6f3) | Plugin claims and reopens read the original module bytes even if an unrelated file matches the display name and length | No proof compares the claimed descriptor contents with the supplied bytes after a file rewrite |
| [3d118ebfd6](https://github.com/kevinheavey/bald/commit/3d118ebfd60e45b4b57e2d2f347e3cdff8ae4490) | Aligned `.tbss` inside a declared `PT_LOAD` leaves the load cursor unchanged for following file data | No proof observes the next section's load address or file offset after an aligned TLS hole |
| [89b3f0a3f7](https://github.com/kevinheavey/bald/commit/89b3f0a3f73b25cfbb722800653f87948283960b) | MinGW LLD splits excluded symbol names only at commas while GNU also accepts colons | The PE option proofs do not observe the parsed exclusion names |
| [c1a5aa5b46](https://github.com/kevinheavey/bald/commit/c1a5aa5b46468eb689a0557a5162fdce53ce0844) | GNU PE garbage collection roots plain object definitions requested with -u while LLD limits optional roots to libraries | No proof checks `optional_includes` against the input kind and driver mode |
| [0524a3b68b](https://github.com/kevinheavey/bald/commit/0524a3b68b0a01d5401b08211a9175ec3326825a) | A failed map file open is reported but permits GNU links to finish and fails LLD links | No proof observes `write_map_file` diagnostics and return status in both modes |
| [82dfb7d6fa](https://github.com/kevinheavey/bald/commit/82dfb7d6fa69f06434418993b60a06563c7601f9) | Structural ELF relinks replay valid cached warnings exactly once on success and leave declined attempts silent | No proof observes the diagnostic sink across replacement success and fallback |
| [56d4c2d37a](https://github.com/kevinheavey/bald/commit/56d4c2d37a8c4a7b2362f42e332de258aa9fa3c7) | LLD preserves the reserved terminal CANTUNWIND row even after merging identical descriptions | No proof observes which boundary `write_table` keeps when intermediate rows compete for the last slot |
| [9327c6da71](https://github.com/kevinheavey/bald/commit/9327c6da71c39ca610cc9519c506b617995fbfd0) | Failure cleanup for a redirected output removes its temporary path only once | No proof observes the second LLD removal after rollback when another creator has reused the temporary path |
| [309675a879](https://github.com/kevinheavey/bald/commit/309675a879cdafec6a9c7928ad0e81704fb830c5) | Resizing the TLS template updates `.tdata` and `.tbss` header alignments under GNU and LLD layout rules | No proof checks emitted section alignments against the current TLS contributions |
| [bd562be568](https://github.com/kevinheavey/bald/commit/bd562be568cb03b84e1a5e0f21622e66f88bda15) | Version-script localization uses the actual symbol table spelling when LLD strips a version suffix | No proof checks `localize_script_records` with a cached global classification differing from the stripped name |
| [0e3329c30b](https://github.com/kevinheavey/bald/commit/0e3329c30b44877b9cb238579f44531cc0814afa) | A non-UTF-8 option name is diagnosed as unknown and distinguished from invalid bytes in a recognized option value | No proof checks `native_option` diagnostic selection for arbitrary native argument bytes |
| [7aef98cfa5](https://github.com/kevinheavey/bald/commit/7aef98cfa553a9144bc62d99a3f0becc36e7a9dd) | Reordering Wasm definitions maps each original owner exactly once even when discarded COMDAT copies share a symbol index | No proof observes `replay_definitions` across a permutation whose destination is another source |
| [8aa4c65c4e](https://github.com/kevinheavey/bald/commit/8aa4c65c4e9286dbe9c88a0c2889c0d009025df7) | A GNU section ASSERT referencing a section symbol leaves the location counter unchanged at any base | No proof checks that the evaluated counter bypasses the section-relative offset adjustment |
| [1f4d00d15a](https://github.com/kevinheavey/bald/commit/1f4d00d15aca4a27af821a7082cc204da3509e43) | Empty GNU NOBITS sections stay with loaded sections and never create an extra load segment | No proof observes `layout_retained` segment counts for empty NOBITS. The same fix also changed ASSERT handling and GNU warning and binding rules |
| [33e18b0b19](https://github.com/kevinheavey/bald/commit/33e18b0b19c0b30f94ab8c3c62ceb677314a09d8) | Reviving a section in an unchanged ELF object must replace stale debug ranges with its live addresses | No proof compares old and rewritten debug units after a previously dead section becomes live |
| [d8c1d8e1d6](https://github.com/kevinheavey/bald/commit/d8c1d8e1d6490ff862c2111d36d55343bc961cb3) | Archive replay must load the saved GNU hidden call counts even when the initial edit set is empty | No proof links owners admitted during replay to the call counts committed after a successful retry |
| [0468bf304b](https://github.com/kevinheavey/bald/commit/0468bf304bd936e578d18360f265745c40be9167) | Script segment layout must reject zero and non-power-of-two page sizes before applying page masks | No proof passes invalid page sizes into script layout and checks rejection |
| [233d7b1e67](https://github.com/kevinheavey/bald/commit/233d7b1e6727134523838674d74a168d788f1a4c) | Script RELRO and empty LOAD mappings must preserve shared-page permissions and neighboring file bytes | No proof checks the loader effects of `relro_off_shared_page` and `empty_load_offset` on overlapping pages |
| [6feaf8cab0](https://github.com/kevinheavey/bald/commit/6feaf8cab03b032e3de3a1dfc501db00aa0bf146) | Every explicit PE function padding amount including `u32::MAX` must remain distinct from the machine default | No proof follows the bare and numeric functionpadmin forms through the padding decision |
| [80e70a2b79](https://github.com/kevinheavey/bald/commit/80e70a2b79ffa4f2f3441d7072b3976f5bcef46e) | GNU script input search must continue past incompatible candidates to the first matching file | No proof checks the sequence of paths accepted or skipped by `probe_script_input` |
| [533e8f371c](https://github.com/kevinheavey/bald/commit/533e8f371c18535c5259a17d41133b9e7c8fce76) | A DSO reference alone must not keep a hidden GNU IR definition externally visible | No proof checks how `forget_hidden_dso_references` classifies hidden and visible definitions |
| [6383950bb7](https://github.com/kevinheavey/bald/commit/6383950bb7918b3cf7fa2dd57bb0355f68cedd71) | LLD mode must infer the target from a lazy archive member even if no member is extracted | No proof carries a lazy ELF identification through target selection with an empty loaded set |
| [62d2e6dd89](https://github.com/kevinheavey/bald/commit/62d2e6dd89a1caabe0b7d513914e95b16c088725) | The lazy GOT header must end on the RELRO protection boundary even when LOAD alignment is larger | No proof checks GOT placement or excess padding when the two page sizes differ |
| [d198b3245a](https://github.com/kevinheavey/bald/commit/d198b3245af656f2ee5012cdcf38a07a4f50b8d2) | GNU DEFINED must recognize a discarded definition regardless of input order and its value must read as zero | No proof checks DEFINED and PROVIDE with a discarded input definition preceding or following the script |
| [336850aad1](https://github.com/kevinheavey/bald/commit/336850aad151f180067ba1363b27ac5aef757ac1) | Synthetic Mach-O frame relocations must reject section ordinals that would spill into the flag bits | No proof checks the 24-bit ordinal limit on the section count after splitting |
| [8247fd05f9](https://github.com/kevinheavey/bald/commit/8247fd05f9c65e91a46a983bef900c2bf24d266f) | A PHDRS LOAD with headers must place its first section beyond the header prefix at the specified load address | No proof relates AT addresses to section file offsets for FILEHDR and PHDRS combinations |
| [700e6d503d](https://github.com/kevinheavey/bald/commit/700e6d503d58b5f7e45fa795e9a11a56a6d8af7f) | In i386 PIC output GOT branches to fixed targets must remain indirect throughout scan and emission | No proof varies load bias and fixed symbol binding for `got32_use` and its consumers |
| [ea265ecc12](https://github.com/kevinheavey/bald/commit/ea265ecc1243245f4f0f779fe138d59856c5a1e7) | RISC-V low relocations must pair by label and obey GNU carry and GOT restrictions or ignore the addend in LLD mode | No proof checks the high relocation selected and the final low field or required rejection |
| [18fe6c2f43](https://github.com/kevinheavey/bald/commit/18fe6c2f4375d4dafa9ba90a56f714786357eb93) | GNU import libraries must terminate their descriptor tables without defining a shared external terminator | No proof checks descriptor termination and symbol uniqueness across whole-archive loads |
| [70b1d358e6](https://github.com/kevinheavey/bald/commit/70b1d358e6cfd7f4468f5e07813d0d0d42550289) | GNU auto-import must use an already defined import slot without extracting a second provider | No proof follows bare references through extraction with a prior definition of the corresponding import slot |
| [3b1b7b5589](https://github.com/kevinheavey/bald/commit/3b1b7b5589ab06b367b7241b613f87d8b78539af) | An absolute PE SECTION sentinel must equal the final section count plus one even after deferred DWARF writes | No proof checks that `finish_deferred` excludes rewritten ranges from the later base relocation adjustment |
| [76f3ceeb23](https://github.com/kevinheavey/bald/commit/76f3ceeb23ec5c5ad85181817cf2cb55f5cb7d0d) | Manifest merging must unify equivalent trustInfo elements across assembly namespaces and reject conflicting levels | No proof compares merged trustInfo identity or conflicting execution levels across schema versions |
| [b3f2cb5989](https://github.com/kevinheavey/bald/commit/b3f2cb5989e81c6afa7120dc95393020d0bb14cf) | Replaying a reproducer must retain the effective incremental layout including chrooted debug detection and overrides | No proof compares the original layout decision to the one made under replay with an archived response |
| [0167882976](https://github.com/kevinheavey/bald/commit/016788297620ea82d6c9124f2dd5d29768d91718) | Explicit cache writes must preserve nonempty regular files lacking a recognized Bald cache signature | No proof checks overwrite permission for an existing file against its header and length |
| [b915266912](https://github.com/kevinheavey/bald/commit/b915266912226e495d71c07a800fe84020f1dc73) | Incremental ELF placement must decline when moved storage escapes data or BSS bounds a shared library observes | No proof combines dynamic symbol references from libraries with the proposed placement and fallback decision |
| [5c1761b468](https://github.com/kevinheavey/bald/commit/5c1761b46889f9b312f011af7c28af7424925e65) | Forwarded Mach-O debug maps must drop the paired `N_FUN` size whenever the function is stripped | No proof checks the emitted sequence of named functions and anonymous size records after address translation |
| [c71cedab26](https://github.com/kevinheavey/bald/commit/c71cedab2656d131c748613f159139930cb26222) | A patched Mach-O unwind section must advertise the entire table after placement and rewriting | No proof compares the visible section header size against the rewritten table when an exact section grows |
| [fcf26448fa](https://github.com/kevinheavey/bald/commit/fcf26448fa1321e3f90beace20c156c5a45016b4) | Mach-O section bounds must identify the routed output section after implicit moves or explicit renames | No proof checks that the two bounds use the routed section instead of creating an empty duplicate |
| [be7b04418e](https://github.com/kevinheavey/bald/commit/be7b04418e63445f4e7719183709f76a919a1f33) | Patched PE alias publics must inherit the terminal provider's function flag even for co-located symbols | No proof compares alias flags against edited and retained provider names and image coordinates |
| [90caaf914c](https://github.com/kevinheavey/bald/commit/90caaf914c7a162a812274735b53a9e847bd8397) | Wasm relinks must keep added data below the published data end and preserve exports from newly pulled members | No proof checks `__data_end` after growth or the export decision for an archive member newly reached by a patch |
| [4ecf8be39e](https://github.com/kevinheavey/bald/commit/4ecf8be39eb3aee8a04b3c8697e69828911b4036) | A PE auto-import alias must have a single PDB publisher when its provider changes | No proof checks disjoint ownership between `alias_edits` and the auto-import ledger |
| [70cdc4365b](https://github.com/kevinheavey/bald/commit/70cdc4365b668f40baa4d3c754d4d56f17a3583e) | PDB public aliases track changes to their underlying definitions during PE patching | No proof checks `alias_edits` against the resulting public records |
| [fcb0033906](https://github.com/kevinheavey/bald/commit/fcb0033906823d65dc0fa1e229be361b2d511132) | Wasm local function identity includes the input unit when two units use the same name | No proof resolves duplicate local names across re-placement |
| [d81a8092b6](https://github.com/kevinheavey/bald/commit/d81a8092b6ea2d7a6b5ff994e1066709048ef8da) | An extra Unix link to a PDB must be reported even when changed ctime invalidates its saved identity | No proof checks the fallback diagnostic after a failed identity check |
| [d69cfb3598](https://github.com/kevinheavey/bald/commit/d69cfb3598076221d5509faf33ac09e4df828080) | Accept a re-dated PDB by identity only with a matching re-dated image | No proof checks the paired timestamps and PDB association |
| [e650f67aff](https://github.com/kevinheavey/bald/commit/e650f67aff731b2677f98c1851042bfb0a81be9a) | Lazy Wasm archive members must agree with the selected memory width | No proof checks the memory64 flag against the expected width during lazy loading |
| [cf37522286](https://github.com/kevinheavey/bald/commit/cf375222861b760b384201b00332f896e314c09b) | A shared compiler PDB must still pass the growth check on an edit with unchanged objects | No proof follows the no-object-change path through type server validation |
| [e81698f0bb](https://github.com/kevinheavey/bald/commit/e81698f0bbcd70d160553c3361b715fc29e603ce) | Gold mode treats a separate -R file argument as a symbols input where appropriate | No proof combines the argument with file classification and the selected dialect |
| [ae7065d6b8](https://github.com/kevinheavey/bald/commit/ae7065d6b8427a7b81c7e6db820bab4dfc79986e) | Omit a Natvis dependency note only when its contents were hashed | No proof ties noted paths to successful hashing |
| [55308c7248](https://github.com/kevinheavey/bald/commit/55308c724849d99322d702d64b9c4a84f899ac39) | A failed link may restore its own renamed output only if it remains unwritten | No proof checks the seal and change time against the bytes restored |
| [950ed65688](https://github.com/kevinheavey/bald/commit/950ed656886aab380f1b30349a2ca37c0e8289b1) | GNU defaults still apply SECTIONS from an explicit /DEF option | No proof follows definition origin through merging section attributes |
| [bdbb504ec5](https://github.com/kevinheavey/bald/commit/bdbb504ec54baff345de1d23aba6d77bde996243) | A Windows worker with an explicit inheritance list must never close unrelated handles by numeric value | No proof relates the spawn mode to the handles closed in the child |
| [532812a810](https://github.com/kevinheavey/bald/commit/532812a8100b2774e54980fef4df9a0b0d8a7fdf) | Only a content-matching predecessor may be restored as a renamed output | No proof links recorded identity and digest to checked restoration |
| [454467e674](https://github.com/kevinheavey/bald/commit/454467e674d1ca26f5fcefc85e74b1bc993a6b42) | Mach-O section headers must exclude reserved private growth bytes | No proof checks `write_segment_with_sects` against size minus `private_tail` |
| [90904a529b](https://github.com/kevinheavey/bald/commit/90904a529b03b97c386a4e17bbf81c3d3dc03b68) | Wasm PIC mode must place the stack bottom at zero independently of the data extent | Common symbol proofs omit layout choosing a stack base for PIC |
| [1fd573847f](https://github.com/kevinheavey/bald/commit/1fd573847f6f5d9278f5d3dc60e36db75deba2d3) | LTO assembly output names must preserve LLVM task IDs even with holes | No proof observes emit mapping a sparse task set to temporary paths |
| [3c5e983d9b](https://github.com/kevinheavey/bald/commit/3c5e983d9b89defc21881fa3aa7bea4ce26a1fd7) | AArch64 stack note handling must apply even without GNU property inputs | No proof exercises `bin_finish` supplying the AArch64 flag for an empty property list |

## Retired (1)

| Fix | Selected behavior | Frozen evidence |
| --- | --- | --- |
| [b81dc88907](https://github.com/kevinheavey/bald/commit/b81dc88907e74e97b3c38077e3fefb9b87ca240d) | Mach-O layout reuse preserves the private tail excluded from a section's visible size | 99d9fe471e removed this plan cache after the fix. The frozen tree has no matching replay target |
