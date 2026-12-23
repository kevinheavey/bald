# Which bounds hid faults in the historical proofs?

The [original review](kani-generality.md#bounded-property-63) classified 63
historical fixes as bounded. This pass started at `d84cbb3f1a`. It changes
the evidence for 44 cases. Two others had already changed since the frozen
review. The 17 cases retained in that pass are covered by a
[follow-up](#follow-up-on-the-remaining-17) below.

We prioritized a bound when one more item could change the result, a fixed
input made two different decisions indistinguishable, or a small piece of
state could summarize an arbitrary prefix. Each row refers to a historical
fix, which can have more than one harness. The
[composition notes](kani-compositions.md) give the precise input domains
and assumptions.

## A real disagreement in ELF unwind handling

The data alignment factor in a DWARF common information entry is signed.
An ordinary read accepted −8 encoded as `78` or as `f8`, eight `ff` bytes
and `7f`. Replacement and conversion skipped this field as an **unsigned**
integer. They rejected the second spelling and could accept an invalid
signed terminal byte of `01`. Both now use signed decoding. The code
alignment factor remains unsigned.

X92 and X93 originally used one-byte factors. The new checks cover all
nine continuation payloads and the signed terminal rule, then verify that
conversion changes only the FDE encoding for a valid ten-byte factor in a
little-endian ELF64 v4 `zR` record. Native tests exercise the original
failure and malformed encodings.

## What a single step establishes

A step can cover an arbitrary history only when its input represents every
reachable prior state, the initial state is covered and the result preserves
the invariant. These arguments concern the stated local operation. They
still rely on the enclosing code supplying the events in order.

| Case | State or domain checked | Fault to reproduce |
| --- | --- | --- |
| ALT3.drain, now the [SessionDrain](../verification/aeneas/SessionDrain.lean) proof | Start with success or any first claim error. Check one more frame, transport failure or EOF through the real drain loop. A separate run checks up to four complete frames. | Continue past a transport error. |
| X97 | Start with no prior ARM unwind description or any saved description. Check which row survives and the new state, including external references. The writer still has three boundaries and a terminal. | Coalesce adjacent external references when merging is enabled. |
| X98, now the [SframeInputs](../verification/aeneas/SframeInputs.lean) proof, and X99 | The SFrame filter is stateless. Check the inputs and header reads for any number of sections at 32-bit indices. X99 still collects four sections. | Narrow the section index to 16 bits. |
| X140 | A prior stack maximum and the current request determine the next maximum under the selected policy. A neighboring memory seal must survive. | Overwrite the maximum with the latest request. |
| X158, now the [DebugMapSizes](../verification/aeneas/DebugMapSizes.lean) proof | The Mach-O suppression bit starts clear. Check any named function or anonymous size from either state, including repeated sizes and terminating translation errors. | Clear suppression on the first skipped size. |
| X193 | An empty run or one owner's bounding interval summarizes earlier accepted placements. Success extends the interval and refusal leaves it intact. The three other runs stay fixed. | Use the latest end as the upper bound even when it shrinks the interval. |

## Other bounds that matter

These checks retain finite limits. Each fault in the middle column is a
separate change to production code, independent of the historical replay.
The last column describes the observation that distinguishes it.

| Case | Fault to reproduce | New distinction |
| --- | --- | --- |
| [PE image base](../crates/bald-pe-write-plan/src/image_base.rs) | Halve the PE32 slot range by clearing bit 27. | Exact offset for any 64-bit final hash and start, plus the real hash scan for zero to three ASCII bytes. |
| [PE2.direct](../crates/bald-pe-range-thunks/src/proofs.rs) | Force both direct branches to use 16-bit reach. | Independent 16-, 21- and 28-bit routes to a shared island. |
| X110 | Skip the identity recheck after verifying the digest. | Replacement inode at the same path must survive rollback. |
| X111 | Allow a second move to replace an armed rollback. | Both name pairs and the first rollback's authority must survive refusal. |
| X112 | Copy header zero into a different TLS header before assigning alignment. | Three independent input headers expose corruption of unrelated bytes. |
| X116 | Treat all optional requests as GNU object roots. | An optional prefix can precede the distinct mandatory request. |
| X119 | Queue the forward permutation in place of the inverse. | A three-cycle distinguishes the two directions. |
| X120 | Reverse the memory64 feature check. | A member can declare its width without importing or defining memory. |
| X121 | Count every nonempty input prefix as one input. | Check both symbol positions after a possible earlier archive. |
| X124 | Search only the first hashed input. | A Natvis digest can follow an unrelated path. |
| X125 | Process only the first DSO-only name. | Both names can lack native users. |
| X142 | Forget the identity captured on retry. | A second read after another change must reuse it. |
| X143 | Publish before checking for missing staging. | Discard can erase a slot but cannot undo a publication attempt. |
| X146 | Check only the first drifted artifact. | A second file still needs its own sealed bytes. |
| X147 | Stop after three warnings. | Check order and duplicates through four warnings after an optional existing diagnostic. |
| X148 | Accept any nonzero saved address. | A different equal-length slice at the same generation must stage its own bytes. |
| X152 | Scan only the first patched object. | Two patched objects can share an alias or only the second can require it. |
| X153 | Check only the first prior caller before retiring an alias. | A remaining outside caller must keep the alias live after patching. |
| X154 | Strip any version suffix. | A non-default definition `f@V` must retain its suffix. |
| X156 | Lose the only inherited caller handle. | Check zero, one and two distinct filtered handles. |
| X157 | Inspect only the first changed server. | A second PDB can veto reuse. |
| X159–X160 | Stop at one RELRO predecessor or choose the lowest matching LOAD. | Look past TLS zero fill and respect the last file mapping among two predecessors. |
| X161 | Key a memo by length without checking the table identity. | Two different tables can share a length and index. |
| X166 | Omit the rescan advance after passing a group member. | Two reference times determine the next eligible member. |
| X167 | Ignore a one-byte earlier data extension. | A later named query must still see the extension. |
| X168 | Assign rank zero when a weak candidate's rank is missing. | A genuinely ambiguous election must refuse without publication. |
| X169 | Drop all default directories. | Check the real iterator across every split of up to four explicit and default paths. |
| X170 | Replace an ambiguous entry with a new body. | A third definition cannot restore uniqueness. |
| X188 | Inspect only the first edited public. | The provider can follow an unrelated edit. |
| X189 | Require just one side of a merge to be in an assembly namespace. | A foreign trustInfo must append independently of execution level. |
| X190 | Apply only the first grouped call delta. | Check a second group, including isolation, zero counts and revival. |
| X191 | Match a Mach-O section by segment alone. | A decoy can share either name and appear on either side. |
| X194 | Fill null thunks with ones. | Check an arbitrary byte and absence of relocations in each slot. |
| X195 | Compare the end address instead of the last occupied byte. | Distinguish page boundaries from interiors for any power-of-two page size. |
| X196 | Scan only the first code chunk. | A discarded or relocated call can precede an implicit call. |
| X197 | Edit only the first DWARF range set. | Check both adjacent records and untouched storage after a shorter contribution. |
| X213 | Return at most two nonempty names. | Five ASCII bytes admit three names. Check every ordered span. |

## Cases retained

X74 and X139 already changed in the [first follow-up](kani-generality.md).
X74 includes a second relocation and a Boolean prefix summary. X139
admits both TLS areas together and checks any legal cursor. The former
relies on continued iteration and the latter on reconstructing valid cursors.

For these 17 cases the last column identifies a worthwhile next check.
These are review findings, without a claim that a new mutant passed.

| Case | Existing evidence | Next gap |
| --- | --- | --- |
| Wasm segments (`ec80ae877f`) | Arbitrary disjoint predecessor and a three-operation history. | Check the concrete ordered map on reverse-adjacent insertions. |
| X44 | Two response files exercise retry and reset. | Connect nested expansion to selector discovery. |
| X46–X47 | All eight short-name bytes in the split check. | Carry longer names through actual COFF placement. |
| X49 | Three calls plus insertion and alignment steps from valid prefixes. | Retrieve the correct cut in a longer log. |
| X50 | Both pruning passes on one branch and separate growth bounds. | Preserve two surviving sites across both passes. |
| X51 | Two providers plus demand and signature transitions. | Reenter a caller during extraction of competing offers. |
| X86–X87 | Header charging and modular addresses for the first member. | Select the right AT expression across multiple LOADs. |
| X101 | All relevant alignment residues and arbitrary start and final lengths. | Check size conversion on a single piece exceeding 32 bits. |
| X102–X103 | Every 32-bit value and a nibble of overflow, then one decoded object. | Propagate independently marked objects through the same link. |
| X107 | Exact cleanup count around name reuse. | Handle unlink failure followed by retry. |
| X113 | Both widths and all fitting private tails. | Give file offsets and virtual addresses distinct origins. |
| X115 | Two disjoint deferred jobs including reversed and adjacent ranges. | Exercise other job orders and count validation before increment. |
| X144 | Six arbitrary bytes cover invalid names, values and directory slices. | Connect longer prefixes to the actual validator. |
| X155 | Metadata fallback and queried paths, with drift admission in X146. | Connect a failed cache read to the fallback. |
| X164 | Entire discard mask for one object with no debug relocations. | Preserve independent frame-header owners during pruning. |
| X185 | Two decoded fields with descending and overlapping windows. | Connect section admission and wire decoding to the byte edits. |
| X187 | Exact replay of two words in both override orders. | Find an explicit option later in a nested response. |

## Verification results for the first pass

Kani 0.68.0 verified 50 clean harnesses and reached all 268 explicit
goals. These include 44 numbered compositions, the two signed alignment
companions, both image-base checks, ALT3.drain and PE2.direct. The short
image-name check uses assertions without separate cover goals.

* In 44 comparisons, an edited implementation passed the previous
  harness with all its goals and failed an assertion in the revised one.
  X159 and X160 test two faults for the same historical fix.
* The two signed alignment companions failed on the original code without
  an injected fault. Both passed on the fix.
* All 46 selected catalog mutations failed at their required assertions.
  Dropping the PE32 field mask also failed both image-base checks.

Fault injections ran in disposable trees. For a subset of the
replays, including X92, X93 and X99, we used
`--no-assertion-reach-checks` to reduce memory use. This skips the
additional assertion reachability queries. Explicit covers, safety checks
and unwind assertions were still required. These counts apply only to the
selected harnesses.

## Reproducing the checks

Use Kani 0.68.0 from a committed revision. The historical replay runner
reads the [composition catalog](../scripts/kani-compositions.tsv) and
the [core catalog](../scripts/kani-mutations.tsv). It checks the clean
proof before editing a disposable checkout. It requires a counterexample
at the named assertion. A compiler error, memory failure, unreached clean
goal or exhausted unwind bound does not count.

```sh
cargo test --locked -p bald-eh-frame-read -p bald-eh-frame-rewrite
cargo kani --lib -Z stubbing -p bald-eh-frame-read --harness signed_data_alignment_agrees_in_scan_and_replacement
cargo kani --lib -Z stubbing -p bald-eh-frame-rewrite --harness conversion_preserves_signed_data_alignment
cargo kani --lib -Z stubbing -p bald-pe-write-plan --harness automatic_base_matches_every_final_hash
cargo kani --tests -Z stubbing -p bald-pe-write-plan --harness automatic_bases_fit_their_field_for_any_start
python3 scripts/kani-mutations.py --exact PE2.direct X92 X93 X97 X99
python3 scripts/kani-mutations.py --exact X124
scripts/check-wasm-width-aeneas.sh /path/to/aeneas
python3 scripts/kani-mutations.py --exact X140 X142 X143 X146 X147 X148 X152 X153 X154 X156 X157 X159 X160 X161
python3 scripts/kani-mutations.py --exact X166 X167 X168 X169 X170 X188 X189 X190 X191 X193 X194 X195 X196 X197 X213
```

For a new fault, edit one production site in a disposable checkout
and run the cited harness directly. Compare the old and revised proofs
with the same edit. For example, in
[`apply.rs`](../crates/bald-elf-replace-state/src/calls/apply.rs) change
`in changes` to `in changes.iter().take(1)` in the loop that applies the
accepted deltas. At `d84cbb3f1a` X190 passed all four goals with this
fault. The revised proof reaches six goals on clean code and fails the
second group's count assertion with the edit.

```sh
cargo kani --lib -Z stubbing -p bald-elf-replace-state \
  --harness replay_commits_the_accepted_delta_against_the_saved_count \
  --output-format terse --jobs 1
```

## Follow-up on the remaining 17

At `1c308ad6fb`, the proofs could pass even if the production code made
each of the mistakes below. A mistake here is a deliberate edit in a
disposable checkout. It does not mean the shipped linker had that bug.
The [composition notes](kani-compositions.md) give the exact input bounds.

| Case | Injected mistake | What distinguishes it now |
| --- | --- | --- |
| WAS4 | Look for a predecessor at or below the exclusive end. | After a single insertion the concrete map must skip a key at the query bound. A native test inserts 128 adjacent claims in reverse order. |
| X44 | Only push child response frames at depth zero. | A nested selector can change an already expanded outer word on retry. |
| X46–X47 | Search only the first eight bytes for a dollar sign. | Place a long name against a retained marker and check splits through 16 bytes. A native test uses a 256-byte namespace. |
| X49 | Remove a restored call by swapping in the last deletion. | The three deletions following it must stay in order. |
| X50 | Check only the first target when pruning branches. | The second branch alone can need a thunk. Both relocation identities must survive. |
| X51 | Suppress competing extraction only for provided names. | A nested reference revisits an already defined name while its caller is suspended. |
| X86–X87 | Always use the first or always the last AT expression. | Each LOAD uses its own cursor even when another has a higher AT. A native test separates them with PT_NOTE. |
| X101 | Narrow a stream length before checking it. | Call the layout conversion with an arbitrary length, including 4 GiB, without allocating the payload. |
| X102–X103 | Treat a single digit as the default or stop after the first object. | Vary numeric spelling and check each object's independent hotpatch flag and prior padding. |
| X107 | Retry a failed temporary unlink. | Check the exact attempts and ownership across rollback and name reuse. Now a native test. |
| X113 | Write the virtual address as the file offset. | Vary both origins independently for ARM and ARM64. |
| X115 | Sort only the first two deferred ranges. | A third range can cover an earlier field. Separately check section numbers at their 16-bit limits. |
| X144 | Stop looking past leading dashes after six bytes. | Vary twelve bytes and run the actual validator with up to 4,096 dashes in a Unix test. |
| X155 | Accept a read one byte over the limit after a successful stat. | File growth can force the same fallback as a missing proof. A Unix test checks actual reads and hard links. |
| X164 | Classify every name beginning with `.eh_frame` as a frame. | The separately live `.eh_frame_hdr` can be the only owner retaining debug info. |
| X185 | Ignore the high offset scale bit in the CREL decoder. | Scaled wire offsets determine which bytes survive a real copy. A native test checks a Clang object with 125 relocation pairs. |
| X187 | Scan only the first two replay words for a layout switch. | The third word can determine the layout, including after native expansion of nested files. |

These remain bounded checks. In particular, the native exercises of actual
file I/O, validator dispatch and complete Wasm replay cover selected inputs.
The Wasm reservation and CREL checks supplement the existing proofs so
that the wider abstract inputs remain covered.

### Repeating the follow-up

In the clean runs, 19 numbered proofs reached 137 goals. The WAS4 history
and the related X149 replay added three each. The five companion proofs
added 16 more, for **159 goals across 26 harnesses**. The old checks
accepted the individual edits above. The revised proofs or their
companions rejected them. All 21 catalog edits failed at their specified
assertions. Some local runs omitted automatic assertion reachability
checks. They still checked all named witnesses and loop unwinding.

Use Kani 0.68.0 from a committed checkout. The last command includes
other proofs in the same crates and checks the companion counts in
[`kani-covers.toml`](../scripts/kani-covers.toml).

```sh
python3 scripts/kani-mutations.py --exact WAS4 X44 X46 X47 X49 X50 X51 X86 X87
python3 scripts/kani-mutations.py --exact X101 X102 X103 X113 X144
python3 scripts/kani-mutations.py --exact X149 X155 X164 X185 X187
python3 scripts/kani.py bald-wasm-replace-check bald-pe-incr-suffix-order bald-pe-driver-lld-options bald-relink-lazy-layout
```

For an independent fault, change `offset.wrapping_shl(scale)` to
`offset.wrapping_shl(scale & 1)` in the [CREL record
decoder](../crates/bald-elf-crel/src/lib.rs). The original X185 takes
already decoded offsets, so its seven goals still pass. The wire proof
fails on both plan admission and the value of the selected output byte.

### Cost of the signed-alignment fix

The [GNU PIE regression](../crates/bald/tests/elf_debug_unwind/eh_frame_output.rs)
assembles an explicit ten-byte encoding of −8. With the old reader the
link failed with `augmentation LEB overflow`. With the fix it produced the
expected one-byte FDE range. All 13 tests in that file passed.

We compared release builds of `1c308ad6fb` with and without the two
unwind-crate changes and corresponding lockfile entry. The comparison
restored those files from `2a9825594e`. Both used Rust 1.100.0, default
features and ThinLTO on the same four-vCPU x86-64 Linux host. This
isolates the earlier fix from the subsequent proof changes.

Each row used 18 pairs, nine in each order, with one and four linker
threads measured separately. The [timing helper](../scripts/bench_exec.py)
measured the linker process through exit with `--no-fork`. Each output
was checked outside the timed interval. The full links used warm input
pages, a fresh output and `BALD_CACHE=0`. All traced input identities
were unchanged. The second run used fresh byte-for-byte copies of both
linkers on tmpfs and equal-length driver paths. Both runs wrote outputs
to tmpfs.

* The general suite comprised four object chains, three C++ builds,
  three archive extraction densities, 12,288 custom sections, a shared
  library and debug and release builds of ripgrep.
* The GNU PIE stress case used 8,192 distinct CIEs with ordinary −8
  encodings and absolute pointers. Untimed checks verified the 8,192
  FDEs and relative pointer encodings with `readelf -wf`.
* The cached relinks changed a function in a C object with 512 helper
  functions. Two sessions of nine measured edits per thread count stayed
  within the reserved unwind space. Every timed link reported
  `replace-link` and produced the expected program output.
* Controls paired identical copies of the fixed linker on four workloads
  with four threads.

The [statistics](../scripts/bench_stats.py) below give equal-weight
geometric means of paired fixed/old wall times and 95% within-row
bootstrap intervals. Positive numbers mean slower. The intervals cover
measurement noise within one run, excluding changes between runs.

| Workload | Original executables | Executable copies on tmpfs |
| --- | ---: | ---: |
| General suite | +14.1% (+10.0 to +18.4%) | −6.9% (−10.6 to −3.1%) |
| 8,192 CIE conversions | +11.4% (−4.5 to +31.3%) | −6.4% (−20.8 to +10.6%) |
| ELF replacement | +8.7% (−4.7 to +23.3%) | −7.8% (−20.9 to +6.9%) |
| Identical-binary controls | −0.9% (−9.8 to +8.8%) | −2.6% (−9.2 to +5.2%) |

The apparent difference reverses even on startup. Interleaving the four
executable paths over 24 rounds of `--version` gave medians of 1.81 ms
before and 2.98 ms after on the original paths, then 2.71 ms before and
2.26 ms after for the copies. This command does no linking. Executable
placement and run-to-run variation can overwhelm the effect of the
decoder. Neither targeted aggregate shows a repeatable regression. These
runs cannot rule out a smaller performance cost.
