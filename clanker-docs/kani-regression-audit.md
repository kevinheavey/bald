# What the linker proofs caught in 100 historical fixes

The Kani suite at [595311ce9c](https://github.com/kevinheavey/bald/commit/595311ce9c9310496195067d642c34792b74b514)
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
`--tests` for the stub encoders, automatic image base, X17 and X19. The catalog
runner selects the appropriate target for its own cases.

The current [Mach-O stub harnesses](../crates/bald-macho-stubs/src/proofs.rs)
exercise the encoder directly. Arm64 and x86-64 check both rejection of
out-of-range slots and decoding of representable displacements. The public
wrapper formats diagnostics and has native tests for both outcomes. On
four local CPUs, checking through the diagnostic path was still running
after two minutes. All four encoder harnesses completed in 16 seconds
with the reachability decision separated from formatting.

| Fix | Harness or catalog entry | Fault restored |
| --- | --- | --- |
| 9aae0f2051 | `objc_stub_reaches_its_selector_and_dispatcher_from_any_address` | Add eight to the dispatcher PC without wrapping |
| fae925fcf2 | `ALT3.drain` | Stop reading at the first failed claim |
| 50faaf81b1 | `arm64_stub_reaches_its_slot_from_any_address`, `x86_64_stub_reaches_its_slot_from_any_address` and the ObjC harness above | Cast page addresses to signed integers before subtraction, or compute the signed x86-64 delta with plain addition and subtraction |
| 9680acd6bd | `automatic_bases_fit_their_field_for_any_start` | Remove the low 32-bit mask on i386 |
| 2564c840a7 | `archive_group_transition` | Allocate an ordinal for GNU `StartLib` inside an existing group |
| 3cfb355188 | `X17` | Consider only the current edits when deciding whether a name is still wanted |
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
| 51df698201 | Partial | The X48 mutation removes the search through other unchanged objects. A surviving call then fails to keep its target live |
| 9e2f8c0545 | Partial | The X49 mutation forgets the last shortened call. Alignment refuses a layout it could have repaired |
| bb6c12a072 | Partial | The X50 mutation trusts the small pre-growth span. The planner discards a branch that will need a thunk |
| e124118346 | Partial | The X51 mutation considers only pending references. A strong undefined signature then fails to extract its provider |
| 44a4dcba35 | Partial | The X52 mutation restores acceptance of the reserved module stream index and fails at the constructor boundary |
| 0c0fa26a97 | Partial | The [X74](relr-proof.md) mutation restores unconditional acceptance when the packed table is missing. The first packable record then fails the fallback assertion |
| 1393a09bd8 | Partial | X83–X85 catch excess bits in the tenth ULEB byte and names that use bytes from the following section. Both original functions also failed when restored together |
| cc979b76ad | Gap | X86–X87 check placement from a GNU LOAD's AT address through the first file-backed section and header mapping. Omitting the header prefix changes both its load address and its file offset |
| 9e257cdf3a | Gap | X88–X89 restore the old i386 GOT branch relaxation for fixed targets. The branch then reaches the wrong address under a nonzero load bias |
| 8ec5154624 | Gap | X90–X91 catch admission of a split section count exceeding 24 bits and detect a stray bit in the emitted Mach-O frame relocation flags |
| a61b38dd22 | Partial | X92–X93 catch the reader rejecting valid GNU v4 records and the rewriter treating the two layout bytes as alignment factors |
| 451cbb9252 | Gap | X95–X96 catch placing the PIC stack after data and omitting heap alignment when only a reference requests it |
| 5a250810ee | Gap | X97 detects a merged intermediate boundary taking the reserved slot for LLD's final CANTUNWIND row |
| 5525da65ed | Partial | X98 catches empty SFrame sections reaching the planner. X99 checks that only the sections consumed by a successful plan are dropped |
| 146c135559 | Partial | X101 detects the old unaligned Mach-O string table after both indirect symbols and a caller-supplied reservation |
| 91d7ea35ce | Gap | X102–X103 catch the explicit maximum PE function padding count collapsing to the default at parse time or when the driver selects the amount |
| e32095b596 | Partial | X106 catches a temporary guard changing attributes on a source name that may have been reused after rename |
| 2469b071d4 | Gap | X107 catches a second removal after rollback when the failed link used a redirected output |
| cd85b67fd4 | Gap | X108 detects eager Wasm symbol lookups on type indices that may exceed the symbol count |
| 99ac99dbfc | Gap | X109 catches aligning the lazy GOT header to the LOAD page instead of the smaller protection page |
| 0d7a6dfbf4 | Gap | X110 checks identity and content before copying or moving a predecessor |
| 418de39cda | Gap | X111 catches rollback of modified bytes even when metadata and change time match |
| 615b1e9e73 | Gap | X112 detects stale TLS section alignments in encoded ELF headers after placement |
| f55c37a1f0 | Gap | X113 detects reserved growth bytes published as Mach-O section contents |
| 0c7bf76617 | Gap | X114 catches dropping explicit SECTIONS directives under GNU defaults |
| 92c0e6498b | Gap | X115 detects a PE SECTION sentinel counting the relocation section twice |
| 5f974a8855 | Gap | X116 detects GNU garbage collection losing an ordinary object definition requested with `-u` |
| 1e58cda0e2 | Partial | X117 detects loss of the LLVMgold index list option for a regular partition |
| a780a759ca | Gap | X118 detects assembly output renamed using dense ordinals despite gaps in LLVM task IDs |
| deb69eaf69 | Gap | X119 detects a Wasm definition moving twice when new and old positions coincide |
| 009ce8d0cf | Gap | X120 detects a mismatched memory width accepted during a lazy Wasm member scan |
| 8d9e175e04 | Gap | X121 catches Gold sending a separate `-R` file operand to the runtime search path |
| b4938e5a51 | Gap | X122 catches a GNU section ASSERT that adds the section base to the location counter twice |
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
| bc8e614b99 | Gap | X213 catches splitting MinGW LLD names at colons by checking all output ranges in order |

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

The [parent of eaa085b715](https://github.com/kevinheavey/bald/blob/4d1611f8c521d127bbce43f49e26e27936117584/crates/bald-layout-script-segments/src/lib.rs#L113-L118)
already rejected zero and non-power-of-two page sizes. Removing that
guard would introduce a new fault. We kept the original denominator and
gave this entry no credit in the follow-up count.

The linker's reference behavior also changed for GNU map files.
[42a1bf3985](https://github.com/kevinheavey/bald/commit/42a1bf39858b43667b5fa887047f2e0c25380cab)
reverted eb1d81b96e to follow binutils 2.44. The frozen sample retains
that entry, but we give no credit for enforcing the superseded behavior.

## Historical Mach-O replays

Two earlier implementations can be checked directly by extracting their
production Rust from Git. Both proofs pass on the fixed revision and fail
on its first parent. Neither result adds a direct catch to the current
tree. Run `python3 verification/macho_replay.py` with Kani 0.68.0 in a
clone containing both commits and their parents. The runner builds
temporary crates without changing the checkout.

* [35a51f4951](../verification/macho_plan_replay.rs) checks the removed
  plan cache. One section has arbitrary representable content and reserve.
  Saving and applying the section must preserve the allocation, private
  tail and visible header size while retaining the new input part. Names
  are interned and storage transports every saved field unchanged. The
  parent reports the reserved bytes as visible content. The current
  [X212](kani-compositions.md#revisiting-the-final-five-entries) checks
  incremental placement through the header repair instead.
* [b2a5fe632e](../verification/macho_overlay_replay.rs) uses the former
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

[X209 and X210](kani-compositions.md#revisiting-the-final-five-entries)
verify the current page-size and map-output policies. Accepting invalid
page sizes would introduce a new bug. Treating GNU map-file failures as
nonfatal would reinstate behavior superseded by the reference linker.
Neither is the selected historical fault.

## Caught (10)

| Fix | Selected behavior | Frozen evidence |
| --- | --- | --- |
| [9aae0f2051](https://github.com/kevinheavey/bald/commit/9aae0f2051d9e54c686569788764764ec63b7590) | The ObjC dispatcher page instruction uses a wrapping PC and reaches every encodable aligned slot | Restoring unchecked addition of eight to the dispatch PC trips integer overflow in `write_objc_stub` |
| [fae925fcf2](https://github.com/kevinheavey/bald/commit/fae925fcf2a64de1dff81ccedd6aab2c77877865) | An LTO batch drains all frames after a failed claim and returns the first error without further callbacks | ALT3.drain stops reading after a failed claim. The consumed frame count is wrong for batches of up to four |
| [50faaf81b1](https://github.com/kevinheavey/bald/commit/50faaf81b14619a57367c575b490cfbdfaa1b434) | Mach-O arm64 and `x86_64` stubs compute representable slot displacements across the signed address boundary without overflow | Signed subtraction overflows in the ARM64 and ObjC page calculations. The x86-64 displacement also overflows when adding six or subtracting |
| [9680acd6bd](https://github.com/kevinheavey/bald/commit/9680acd6bdad5e99ac42bb7cce1c2c24fbf150bd) | GNU i386 automatic image bases always fit the 32-bit ImageBase field | Dropping the final mask violates the PE32 upper bound for a symbolic start and an ASCII name up to three bytes |
| [2564c840a7](https://github.com/kevinheavey/bald/commit/2564c840a7bdf929a7ea381cd6fdb50a81fbd601) | Opening and closing a lazy library inside a GNU archive group preserves the outer rescan identity | Allocating a new ordinal on GNU StartLib inside a group breaks the next ordinal and the exhaustion decision |
| [3cfb355188](https://github.com/kevinheavey/bald/commit/3cfb3551880af72ab4718a2718070db66ad94a1a) | After a second edit a retained entry's prevailing weak call keeps the moved callee live | X17 omits retained demand. The weak callee has the wrong liveness after a second edit. The proof supplies the reachability verdict |
| [260df97560](https://github.com/kevinheavey/bald/commit/260df97560328aa35ff3594f66e19ce7b0fe3800) | A backward branch that crosses its own thunk group must still reach after insertion and padding | X19 with the retry disabled misses a required veneer for a backward branch across its own group |
| [0d301371cf](https://github.com/kevinheavey/bald/commit/0d301371cfe4b9c597e9bba96e84c707b975f7a8) | An aligned reachable ARM64 target must use a direct branch even when a thunk is reserved | PE2.direct forces a reserved thunk even when the target fits. The selected instruction differs from the direct encoding |
| [bf9fbee8c1](https://github.com/kevinheavey/bald/commit/bf9fbee8c16a8359db8a9344fb0a52f0405ec7e2) | A shifted overflow index must never become the empty-page marker | Allowing index 32767 makes the encoded start indistinguishable from the empty marker. The acceptance check fails |
| [ec80ae877f](https://github.com/kevinheavey/bald/commit/ec80ae877f2aeac8bdce1b4fea8a5ce88396a7fc) | Reject every Wasm segment claim whose exclusive end overflows even for empty segments | Saturating the end admits an overflowing claim in a sequence of three |

## Partial (29)

| Fix | Selected behavior | Frozen evidence |
| --- | --- | --- |
| [4ab99baeb1](https://github.com/kevinheavey/bald/commit/4ab99baeb19f027f897fb8af53de54ecbc4ce72d) | Legacy GOTPCREL loads never use immediate rewrites that could corrupt the preceding instruction | `reach_with_layout_and_emission_margins` checks legacy MOV but also admits impossible legacy ALU cases that fail on the fixed code |
| [e32095b596](https://github.com/kevinheavey/bald/commit/e32095b59683797b47e4c00999932fef07038abc) | After a rename the temporary guard must leave a reused source path untouched | ALT1 models disarming as clearing a flag so restoring `TempPath::keep` in the real callback escapes its check |
| [559efca463](https://github.com/kevinheavey/bald/commit/559efca463b413cf3ba69448af81083b2ca8ec0c) | A later response file selecting MSVC causes earlier files to be read again with Windows quoting even without LINK | DRV3 `nested_response_files_splice_tokens_in_place` checks expansion order without forcing a quoting change on a later file |
| [0c0fa26a97](https://github.com/kevinheavey/bald/commit/0c0fa26a97923cba804c08c833aed2de013f1122) | When packing is required the first packable relocation forces a full link if no RELR table exists | X09 `removing_all_sites_retains_unpacked_rela` enters the table rewrite directly and skips the missing-table decision |
| [204637fdff](https://github.com/kevinheavey/bald/commit/204637fdff029489971cd1cfcf609a3c2cc22ff3) | Resized TLS storage stays disjoint from the contiguous ordinary data and GOT prefix across patches | `aligned_tail_preserves_the_used_prefix` proves `Cursor::take_tail` but does not check that the TLS planner selects it |
| [9f55df78a7](https://github.com/kevinheavey/bald/commit/9f55df78a702bdce4e1e756bda886f55e75e8c11) | Unchanged members of a rebuilt archive still count as users of definitions in changed objects | X17 checks retained caller demand but bypasses the `live_users` filter on changed archive paths |
| [146c135559](https://github.com/kevinheavey/bald/commit/146c135559b485b5ebdf3744930168a69203d858) | The Mach-O string pool starts on an eight-byte boundary after indirect symbols and reserved space | MAC1 `three_pieces_tile_the_suffix_or_decline` checks writes at supplied offsets without computing the string pool start |
| [1e58cda0e2](https://github.com/kevinheavey/bald/commit/1e58cda0e29a45f69f1053606ee7271e0cd710cf) | Index-only LLVM output must retain the regular partition and list only ThinLTO jobs regardless of saved stages | `elf_preserves_index_list_operands_in_order_for_the_gold_plugin` omits LLVM output and mixed partitions |
| [1393a09bd8](https://github.com/kevinheavey/bald/commit/1393a09bd80a77e1691b6822e7e6d4bb90156bd8) | A Wasm custom name and its length must fit their own section and reject overflowing ULEB lengths | `padded_data` bounds its count to two bytes and never checks `custom_name` or a tenth byte |
| [5525da65ed](https://github.com/kevinheavey/bald/commit/5525da65ed3d54f4f2db25d75a929322a292597f) | Empty SFrame inputs must contribute nothing to the merged unwind table | `ordered_and_sparse_offsets` starts with three FDEs and skips input admission |
| [51df698201](https://github.com/kevinheavey/bald/commit/51df69820101684cfa6f59b84dbcaf26554a603d) | An unchanged inter-object reference must keep a section live when an edit breaks its recorded parent chain | `a_relaid_entry_keeps_the_weak_call_to_the_moved_callee` supplies the rescue verdict and bypasses the search across unchanged objects |
| [9e2f8c0545](https://github.com/kevinheavey/bald/commit/9e2f8c054590cb70c55bb21ef59982bca41c8d3c) | When alignment needs more bytes than marked padding allows, restore the last eligible shortened RISC-V call | `padding_matches_surviving_bytes` detects insufficient padding but never restores a call or recomputes alignment |
| [a61b38dd22](https://github.com/kevinheavey/bald/commit/a61b38dd22f1720586df2ebe9b671fc803fa611d) | GNU CIE version 4 decoding and rewriting must consume and validate both address fields before alignment factors | `mixed_formats_advance_to_the_terminator_or_fail_once` checks record boundaries without decoding CIE augmentations |
| [bf18dea97b](https://github.com/kevinheavey/bald/commit/bf18dea97b2941fe39e6d617cab6be49b542aa87) | Inserting the default version must invalidate cached classifications for shifted version nodes | `exact_collisions_obey_list_precedence` builds one index and never reuses a cached classification after insertion |
| [bb6c12a072](https://github.com/kevinheavey/bald/commit/bb6c12a0726c0474491f047b95b66b52cd11fdea) | ARM64 thunk planning must retain cross-section branches that incremental tail reserves could put out of range | `margin_covers_every_aligned_drift` checks a supplied margin and misses the early span shortcut in sites |
| [e124118346](https://github.com/kevinheavey/bald/commit/e1241183469132e51c46c2e6f450e1af85c1e8fb) | A Wasm function name left undefined by signature selection must still extract a later lazy provider | `repeated_wasm_providers_preserve_member_order_across_selection_changes` checks provider order without signature variants |
| [6add2910f7](https://github.com/kevinheavey/bald/commit/6add2910f70c5872cbf3f5a57471b5cd9cdb0cd2) | Reproducer response files must omit both separate and joined cache path options | `elf_capture_consumes_the_output_operand` checks option grouping but never inspects cache filtering or response bytes |
| [eb7c7c6a31](https://github.com/kevinheavey/bald/commit/eb7c7c6a31c9fb82b33015a32b920d3510159d47) | Dead functions named by symbols must contribute no compact unwind entry even at image base zero | `merged_entries_match_fresh_precedence_and_boundaries` receives resolved rows and never checks dead symbol placement |
| [11362691e1](https://github.com/kevinheavey/bald/commit/11362691e1169c2346cc6d8c28e7316dd97eae9a) | A partial Wasm link must preserve implicit calls on table zero even when it also emits explicit table symbols | WAS2 `resolved_import_precedes_the_implicit_table` substitutes a symbol-less pin check and omits partial-link flags and PIC writes |
| [91a96229ab](https://github.com/kevinheavey/bald/commit/91a96229ab529b5ebceca408bf96eba4d8638d80) | Wasm COMDATs and signature variants must resolve in encounter order and discarded definitions retain their binding | `repeated_wasm_providers_preserve_member_order_across_selection_changes` omits nested parse order and discarded symbol binding |
| [c0e4723029](https://github.com/kevinheavey/bald/commit/c0e47230292dd04e6cd38b0f6c4c10510c12b776) | COFF placement compares everything after the first dollar sign | `after_removal_fits_agrees_with_every_retained_contribution` uses a single separator |
| [44a4dcba35](https://github.com/kevinheavey/bald/commit/44a4dcba35d8842c4a50c2526b097707267b71a3) | A PDB module stream index cannot be the nil value 65535 | DBI file information proofs check names and counts without exercising `ModuleStreamIndex::new` |
| [b2a5fe632e](https://github.com/kevinheavey/bald/commit/b2a5fe632e7d62e5e8a1c539660f6b8b3791e66a) | A short resident page must refuse an overlong chunk when the write limit grows | The write proofs use full pages at a fixed limit |
| [6024cd022b](https://github.com/kevinheavey/bald/commit/6024cd022b54e977e9e1eeaf9f78f56c5d2d83ea) | Discard unrooted script frames before marking debug sections | GC closure checks do not observe the order of the frame sweep and debug marking |
| [71b39efdf4](https://github.com/kevinheavey/bald/commit/71b39efdf450f4eae1f27bc1cb3acfc9f8dc86b1) | Relocating growing COFF sections preserves order between lower and higher suffixes | The fits proof handles a run in isolation and omits the final placement across all namespaces |
| [62b57e6568](https://github.com/kevinheavey/bald/commit/62b57e6568bc301f32f814e0e1de2b358838aa7b) | Ordered private PE code contributions survive re-placement | Ordered row geometry alone cannot establish survival after reflow |
| [704fcfb751](https://github.com/kevinheavey/bald/commit/704fcfb751af30ef78348f90a557692adf690b03) | Replace an absent ELF owner with a strong definition or the earliest selected weak provider | `unique_owner_step_agrees_with_full_link_binding` checks `select_owner` but not elect ordering weak candidates |
| [738e631dce](https://github.com/kevinheavey/bald/commit/738e631dcea24104d35b7e0b62ebb96699997c4b) | Rescuing a section below a changed root must preserve its live descendants | `a_relaid_entry_keeps_the_weak_call_to_the_moved_callee` substitutes the rescue verdict and misses `Reach::walk` propagation |
| [8d69f90451](https://github.com/kevinheavey/bald/commit/8d69f90451c497ea64f62f114bf1f75dcac0eed4) | Lazy ELF patches must preserve every supported CREL relocation field | CREL decoding proofs omit build collecting the preserved byte ranges |

## Gaps (60)

| Fix | Selected behavior | Frozen evidence |
| --- | --- | --- |
| [cd85b67fd4](https://github.com/kevinheavey/bald/commit/cd85b67fd48e0630dff696e743e5a51285bd954c) | Wasm import discovery resolves only symbol-bearing relocations even when the type table is larger | No proof observes whether a type index reaches symbol resolution |
| [d3ba2d0eeb](https://github.com/kevinheavey/bald/commit/d3ba2d0eeb4c84adb7282622c4d95a80d7c350a7) | A declined ELF replacement releases its staged output so a full link can reuse the transaction | No proof follows a required ledger failure through ProvisionalImage cleanup and fallback |
| [aaf3afc8b1](https://github.com/kevinheavey/bald/commit/aaf3afc8b1e29e07dc97ccc7f538ebbefd4e38d4) | Only a successful refresh may certify the output identity captured before release | No proof observes a failed capture followed by replacement of the output before teardown |
| [fdcd5bc406](https://github.com/kevinheavey/bald/commit/fdcd5bc4063c8c355a735cf1cb931a94e6f62814) | Plugin claims and reopens read the original module bytes even if an unrelated file matches the display name and length | No proof compares the claimed descriptor contents with the supplied bytes after a file rewrite |
| [601cbce8a1](https://github.com/kevinheavey/bald/commit/601cbce8a12763567463ecc33a548e42285db3ae) | Aligned `.tbss` inside a declared `PT_LOAD` leaves the load cursor unchanged for following file data | No proof observes the next section's load address or file offset after an aligned TLS hole |
| [bc8e614b99](https://github.com/kevinheavey/bald/commit/bc8e614b9942a6d77eb37d4499424590b5956719) | MinGW LLD splits excluded symbol names only at commas while GNU also accepts colons | The PE option proofs do not observe the parsed exclusion names |
| [5f974a8855](https://github.com/kevinheavey/bald/commit/5f974a8855191a8f6e88ee847a1dd279db07db67) | GNU PE garbage collection roots plain object definitions requested with -u while LLD limits optional roots to libraries | No proof checks `optional_includes` against the input kind and driver mode |
| [eb1d81b96e](https://github.com/kevinheavey/bald/commit/eb1d81b96e1531b2972cc1e42a1aa328bda3ad5e) | A failed map file open is reported but permits GNU links to finish and fails LLD links | No proof observes `write_map_file` diagnostics and return status in both modes |
| [7f22ffe380](https://github.com/kevinheavey/bald/commit/7f22ffe3804b43e180b468dd555534a36e402474) | Structural ELF relinks replay valid cached warnings exactly once on success and leave declined attempts silent | No proof observes the diagnostic sink across replacement success and fallback |
| [5a250810ee](https://github.com/kevinheavey/bald/commit/5a250810eeb79fb2ceb80ac8aeeca5f1b240b5eb) | LLD preserves the reserved terminal CANTUNWIND row even after merging identical descriptions | No proof observes which boundary `write_table` keeps when intermediate rows compete for the last slot |
| [2469b071d4](https://github.com/kevinheavey/bald/commit/2469b071d47e66a00802534536872c55a61be9d5) | Failure cleanup for a redirected output removes its temporary path only once | No proof observes the second LLD removal after rollback when another creator has reused the temporary path |
| [615b1e9e73](https://github.com/kevinheavey/bald/commit/615b1e9e73aebbde46b41baf04c6498a208d1135) | Resizing the TLS template updates `.tdata` and `.tbss` header alignments under GNU and LLD layout rules | No proof checks emitted section alignments against the current TLS contributions |
| [6473879e17](https://github.com/kevinheavey/bald/commit/6473879e17f854cc1ae1e71ee504477a7401d147) | Version-script localization uses the actual symbol table spelling when LLD strips a version suffix | No proof checks `localize_script_records` with a cached global classification differing from the stripped name |
| [ac71722d58](https://github.com/kevinheavey/bald/commit/ac71722d587b7128babfb4dce5553e1093302fbf) | A non-UTF-8 option name is diagnosed as unknown and distinguished from invalid bytes in a recognized option value | No proof checks `native_option` diagnostic selection for arbitrary native argument bytes |
| [deb69eaf69](https://github.com/kevinheavey/bald/commit/deb69eaf6921cdcfc9521774e692972ffb00c9c8) | Reordering Wasm definitions maps each original owner exactly once even when discarded COMDAT copies share a symbol index | No proof observes `replay_definitions` across a permutation whose destination is another source |
| [b4938e5a51](https://github.com/kevinheavey/bald/commit/b4938e5a512b5c0d2537270d4e65605b40dd0e04) | A GNU section ASSERT referencing a section symbol leaves the location counter unchanged at any base | No proof checks that the evaluated counter bypasses the section-relative offset adjustment |
| [d0f5d44ed6](https://github.com/kevinheavey/bald/commit/d0f5d44ed6ad828b44e646b13fa6f7a18681aeba) | Empty GNU NOBITS sections stay with loaded sections and never create an extra load segment | No proof observes `layout_retained` segment counts for empty NOBITS. The same fix also changed ASSERT handling and GNU warning and binding rules |
| [cfa78535b3](https://github.com/kevinheavey/bald/commit/cfa78535b37accfb5571b231be095b1c473aa4e5) | Reviving a section in an unchanged ELF object must replace stale debug ranges with its live addresses | No proof compares old and rewritten debug units after a previously dead section becomes live |
| [768197a7c7](https://github.com/kevinheavey/bald/commit/768197a7c790d59666dc5d4783a894fa445f1603) | Archive replay must load the saved GNU hidden call counts even when the initial edit set is empty | No proof links owners admitted during replay to the call counts committed after a successful retry |
| [eaa085b715](https://github.com/kevinheavey/bald/commit/eaa085b71555bf349391aa55ac9111a1f413c1fa) | Script segment layout must reject zero and non-power-of-two page sizes before applying page masks | No proof passes invalid page sizes into script layout and checks rejection |
| [d1d8a0b027](https://github.com/kevinheavey/bald/commit/d1d8a0b027f17642fc2eace5c0bd0b98ce5cccc1) | Script RELRO and empty LOAD mappings must preserve shared-page permissions and neighboring file bytes | No proof checks the loader effects of `relro_off_shared_page` and `empty_load_offset` on overlapping pages |
| [91d7ea35ce](https://github.com/kevinheavey/bald/commit/91d7ea35ceeb989e7653a060ba1b1822a38b3918) | Every explicit PE function padding amount including `u32::MAX` must remain distinct from the machine default | No proof follows the bare and numeric functionpadmin forms through the padding decision |
| [279d6e59e7](https://github.com/kevinheavey/bald/commit/279d6e59e75520dc9891c4e9ecfd1d55201f67e9) | GNU script input search must continue past incompatible candidates to the first matching file | No proof checks the sequence of paths accepted or skipped by `probe_script_input` |
| [af3803d1dc](https://github.com/kevinheavey/bald/commit/af3803d1dcc329f673d1060c87544ed67b2a0495) | A DSO reference alone must not keep a hidden GNU IR definition externally visible | No proof checks how `forget_hidden_dso_references` classifies hidden and visible definitions |
| [296ba9c217](https://github.com/kevinheavey/bald/commit/296ba9c217184d6437b309d8cb5ed076ef78d4d3) | LLD mode must infer the target from a lazy archive member even if no member is extracted | No proof carries a lazy ELF identification through target selection with an empty loaded set |
| [99ac99dbfc](https://github.com/kevinheavey/bald/commit/99ac99dbfcac79dfacb9305704cbed690c523392) | The lazy GOT header must end on the RELRO protection boundary even when LOAD alignment is larger | No proof checks GOT placement or excess padding when the two page sizes differ |
| [ce64544f58](https://github.com/kevinheavey/bald/commit/ce64544f58a13de14ef02f0e3c33ab45e77d36c0) | GNU DEFINED must recognize a discarded definition regardless of input order and its value must read as zero | No proof checks DEFINED and PROVIDE with a discarded input definition preceding or following the script |
| [8ec5154624](https://github.com/kevinheavey/bald/commit/8ec5154624990ee5f7020ec24347666870ccfe82) | Synthetic Mach-O frame relocations must reject section ordinals that would spill into the flag bits | No proof checks the 24-bit ordinal limit on the section count after splitting |
| [cc979b76ad](https://github.com/kevinheavey/bald/commit/cc979b76ad6b2c523627e3f29db7f60cb9354a9b) | A PHDRS LOAD with headers must place its first section beyond the header prefix at the specified load address | No proof relates AT addresses to section file offsets for FILEHDR and PHDRS combinations |
| [9e257cdf3a](https://github.com/kevinheavey/bald/commit/9e257cdf3a6a6dda2c9f890b7b4387829c43ee86) | In i386 PIC output GOT branches to fixed targets must remain indirect throughout scan and emission | No proof varies load bias and fixed symbol binding for `got32_use` and its consumers |
| [591f17ebf3](https://github.com/kevinheavey/bald/commit/591f17ebf3be1d538a834376595838b36cfb378c) | RISC-V low relocations must pair by label and obey GNU carry and GOT restrictions or ignore the addend in LLD mode | No proof checks the high relocation selected and the final low field or required rejection |
| [9ae53db816](https://github.com/kevinheavey/bald/commit/9ae53db816894fb9db32964b5e1a5c3c9985ae4f) | GNU import libraries must terminate their descriptor tables without defining a shared external terminator | No proof checks descriptor termination and symbol uniqueness across whole-archive loads |
| [2bb7ab6c79](https://github.com/kevinheavey/bald/commit/2bb7ab6c79dd8afa3ec5b30f139deef6beb29d27) | GNU auto-import must use an already defined import slot without extracting a second provider | No proof follows bare references through extraction with a prior definition of the corresponding import slot |
| [92c0e6498b](https://github.com/kevinheavey/bald/commit/92c0e6498b391c6f69207c53f9b788ac2bd3aca0) | An absolute PE SECTION sentinel must equal the final section count plus one even after deferred DWARF writes | No proof checks that `finish_deferred` excludes rewritten ranges from the later base relocation adjustment |
| [b8bef15256](https://github.com/kevinheavey/bald/commit/b8bef15256f5a075d5e0c06ca792128c74bc83b3) | Manifest merging must unify equivalent trustInfo elements across assembly namespaces and reject conflicting levels | No proof compares merged trustInfo identity or conflicting execution levels across schema versions |
| [19237d6443](https://github.com/kevinheavey/bald/commit/19237d64437fa3dec9f2ebe55c0b966a24d196dd) | Replaying a reproducer must retain the effective incremental layout including chrooted debug detection and overrides | No proof compares the original layout decision to the one made under replay with an archived response |
| [7adb344a53](https://github.com/kevinheavey/bald/commit/7adb344a53ba3dc905fbe68fb9587766cf3dd343) | Explicit cache writes must preserve nonempty regular files lacking a recognized Bald cache signature | No proof checks overwrite permission for an existing file against its header and length |
| [926e8e7f17](https://github.com/kevinheavey/bald/commit/926e8e7f17e980a418baf012aec8943e61efea35) | Incremental ELF placement must decline when moved storage escapes data or BSS bounds a shared library observes | No proof combines dynamic symbol references from libraries with the proposed placement and fallback decision |
| [1929b27fac](https://github.com/kevinheavey/bald/commit/1929b27fac5131507a1eb54340fbc966bea9e8fe) | Forwarded Mach-O debug maps must drop the paired `N_FUN` size whenever the function is stripped | No proof checks the emitted sequence of named functions and anonymous size records after address translation |
| [415742323c](https://github.com/kevinheavey/bald/commit/415742323c3b27c38b56f5e9398a521cdbc0c049) | A patched Mach-O unwind section must advertise the entire table after placement and rewriting | No proof compares the visible section header size against the rewritten table when an exact section grows |
| [1e2bd57db1](https://github.com/kevinheavey/bald/commit/1e2bd57db1a5eb50f278e4f28f089899b2bb67fe) | Mach-O section bounds must identify the routed output section after implicit moves or explicit renames | No proof checks that the two bounds use the routed section instead of creating an empty duplicate |
| [e9a3e5464f](https://github.com/kevinheavey/bald/commit/e9a3e5464f5aaa2f95f3d024466adfe0ec1eeb40) | Patched PE alias publics must inherit the terminal provider's function flag even for co-located symbols | No proof compares alias flags against edited and retained provider names and image coordinates |
| [932e602bf8](https://github.com/kevinheavey/bald/commit/932e602bf89ecfed30b4447f72fa8cd30c0fa606) | Wasm relinks must keep added data below the published data end and preserve exports from newly pulled members | No proof checks `__data_end` after growth or the export decision for an archive member newly reached by a patch |
| [c0eb7831db](https://github.com/kevinheavey/bald/commit/c0eb7831dbd9177ae6e6cf986df426ac6ba5adaf) | A PE auto-import alias must have a single PDB publisher when its provider changes | No proof checks disjoint ownership between `alias_edits` and the auto-import ledger |
| [9bfb7ae396](https://github.com/kevinheavey/bald/commit/9bfb7ae396eb66dc963cda2fd076cf790de142f8) | PDB public aliases track changes to their underlying definitions during PE patching | No proof checks `alias_edits` against the resulting public records |
| [fdba56ef81](https://github.com/kevinheavey/bald/commit/fdba56ef8124b9c68ee2576780f4d424ad1ac9eb) | Wasm local function identity includes the input unit when two units use the same name | No proof resolves duplicate local names across re-placement |
| [aa61fc1b5b](https://github.com/kevinheavey/bald/commit/aa61fc1b5b23eec4894bdff6d034b63a9e3d7940) | An extra Unix link to a PDB must be reported even when changed ctime invalidates its saved identity | No proof checks the fallback diagnostic after a failed identity check |
| [6170eee70f](https://github.com/kevinheavey/bald/commit/6170eee70f83650026c6ffe54d9fb29731d8916d) | Accept a re-dated PDB by identity only with a matching re-dated image | No proof checks the paired timestamps and PDB association |
| [009ce8d0cf](https://github.com/kevinheavey/bald/commit/009ce8d0cff097ae3661bf6481aad7390beccd4a) | Lazy Wasm archive members must agree with the selected memory width | No proof checks the memory64 flag against the expected width during lazy loading |
| [310e7f6421](https://github.com/kevinheavey/bald/commit/310e7f6421456be00becd90877b0a564055b5283) | A shared compiler PDB must still pass the growth check on an edit with unchanged objects | No proof follows the no-object-change path through type server validation |
| [8d9e175e04](https://github.com/kevinheavey/bald/commit/8d9e175e0486adddd30b42af9e349ad28123568c) | Gold mode treats a separate -R file argument as a symbols input where appropriate | No proof combines the argument with file classification and the selected dialect |
| [3e0677519c](https://github.com/kevinheavey/bald/commit/3e0677519c6e94f098b3d1e76e7a072aedfccbb2) | Omit a Natvis dependency note only when its contents were hashed | No proof ties noted paths to successful hashing |
| [418de39cda](https://github.com/kevinheavey/bald/commit/418de39cdaf46452ce3e0f906ddb8303eb7a82b6) | A failed link may restore its own renamed output only if it remains unwritten | No proof checks the seal and change time against the bytes restored |
| [0c7bf76617](https://github.com/kevinheavey/bald/commit/0c7bf766170e6b8a767df13088fa208b390e1d07) | GNU defaults still apply SECTIONS from an explicit /DEF option | No proof follows definition origin through merging section attributes |
| [07b260d335](https://github.com/kevinheavey/bald/commit/07b260d335934670aa848f2d5a702795566f15da) | A Windows worker with an explicit inheritance list must never close unrelated handles by numeric value | No proof relates the spawn mode to the handles closed in the child |
| [0d7a6dfbf4](https://github.com/kevinheavey/bald/commit/0d7a6dfbf4e87cf1da782182c740b9d0d7f9e474) | Only a content-matching predecessor may be restored as a renamed output | No proof links recorded identity and digest to checked restoration |
| [f55c37a1f0](https://github.com/kevinheavey/bald/commit/f55c37a1f0f55e1c8103298547019dfc42406318) | Mach-O section headers must exclude reserved private growth bytes | No proof checks `write_segment_with_sects` against size minus `private_tail` |
| [451cbb9252](https://github.com/kevinheavey/bald/commit/451cbb9252faaa99fe46a2f9827f75504e6b576b) | Wasm PIC mode must place the stack bottom at zero independently of the data extent | Common symbol proofs omit layout choosing a stack base for PIC |
| [a780a759ca](https://github.com/kevinheavey/bald/commit/a780a759ca0f835e7e4bb750eba7d0ca54f86be9) | LTO assembly output names must preserve LLVM task IDs even with holes | No proof observes emit mapping a sparse task set to temporary paths |
| [757477fe0b](https://github.com/kevinheavey/bald/commit/757477fe0b3129131891ee7e8a48a9e839e77b76) | AArch64 stack note handling must apply even without GNU property inputs | No proof exercises `bin_finish` supplying the AArch64 flag for an empty property list |

## Retired (1)

| Fix | Selected behavior | Frozen evidence |
| --- | --- | --- |
| [35a51f4951](https://github.com/kevinheavey/bald/commit/35a51f4951b95492e8d2b94307ccfe89514115e4) | Mach-O layout reuse preserves the private tail excluded from a section's visible size | 99d9fe471e removed this plan cache after the fix. The frozen tree has no matching replay target |
