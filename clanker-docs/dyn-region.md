# MEMORY allocation, OVERLAY and declared program headers

[DynRegion](../verification/DynRegion.lean) applies the Lean MIR decoder
to all 30 normal blocks of the production `RegionChecks::place` method.
The two cleanup blocks are treated as traps.
`compiled` proves the cursor and diagnostic decision for every recognized
body, input range, cursor, mode and section. The arithmetic uses saturating
64-bit endpoints and the untruncated sum for exhaustion. The hand-written
operation semantics assume the stated comparison, integer and method
contracts, including the exhaustion test in `check`. The model tracks
whether a diagnostic was recorded and omits its text and multiplicity.

`accepted` and `finalPass` characterize success by an inductive trace.
Each cursor must stay at or below the bank end. GNU also requires each
start to be at or above the origin. A violation records a diagnostic
while placement continues. Moving back into range later preserves the
failure. `provisional` proves that a deferred pass returns the cursor
computed by all the steps even when there were diagnostics.
`fits` connects this bound to the actual end of each advancing section
when that end is representable.
For an advancing section outside the bank, LLD adds the size to the
larger of the old cursor and the section start, saturating at the 64-bit
limit. Inside the bank an overlay keeps the largest end seen so far.

[DynRegionOverlay](../verification/DynRegionOverlay.lean) models MEMORY
attribute selection and GNU versus LLD write and negation rules. `first`
identifies the first matching filter. `least` uses the [alignment
proof](dyn-place.md) to show when a section fits. For an arbitrary list
of overlay sizes, `packed` proves the final address is the start plus
the largest member. `member` and `separated` give common virtual addresses
and consecutive load ranges in input order. `loadEnd` proves the LLD
separate load cursor calculation even when an inherited load address differs.
The [reference linker](link-reference.md#rom-overlays) uses the same
member locations to construct and audit static ROM overlays.

[DynRegionPhdr](../verification/DynRegionPhdr.lean) resolves membership,
including repeated declaration names, explicit tags and inherited tags.
It excludes untagged GNU NOLOAD and restricts inherited interpreter
headers. `carries` connects command history to segment membership.
`physicalMember` bounds the contributing load ranges including gaps.
`count_headers` and `tableRoom` connect replacement PHDRS to the
[generic header bounds](dyn-headers.md). `tableMapped` proves the
header-only PT_PHDR interval.

[DynRegionImage](../verification/DynRegionImage.lean) reads script tokens
and ET_REL sections before examining the linked ELF. `verified` proves
that successful replay recovers the predicted ordered PHDR fields inside
the table and every planned section's type, offset, size and address.

## Correspondence and scope

The MIR replay rejects 70 instruction and edge changes. A Rust probe
checks 1,920 inputs with and without a subsequent reset to the origin,
each with deferred and final checks, for 7,680 walks. It also checks
1,024 overlay updates. Cases include exact fits, saturation, backwards
moves and repeated maximum changes.
The overlay probe uses the LLD cursor after each member. GNU updates the
cursor to the largest end when the overlay closes.
The native matrix covers 48 links, 336 program headers and 408 output
sections. It rejects 4,464 field changes and checks 16 production errors
for unknown tags or exhausted banks. It includes separate VMA and load
banks, implicit region selection, overlays of two through five members,
inherited tags, NOBITS, explicit flags, custom types and a FILEHDR LOAD.
Some scripts use `REGION_ALIAS` before or after `PHDRS` and mix direct
and aliased references to the same ROM and RAM cursors.

The combined comparison covers x86-64 ELF64, a 4 KiB page, one input,
[computed bank bounds](../verification/DynScriptBankExpressions.lean),
decimal program header arguments, simple selectors, allocated data and
code, distinct load banks, contiguous members and the checked PHDRS grammar. Bare tag
history starts empty in these links and every nonempty region of the
file has an explicit first tag. Full expression dependencies in MEMORY,
arbitrary script ordering and discarded commands, anchored orphans,
implicit prefix membership, interrupted overlays, empty header defaults,
load AT rewrites across segments, and unrelated section bytes are outside
this combined theorem. The independent cursor and membership lemmas also
apply to other inputs under their stated hypotheses.

With DynRegion, DynRegionOverlay, DynRegionPhdr and DynRegionImage
compiled in sequence after DynRust, DynHeadersFinal, DynScriptParse and
DynFlowInput, use these commands from the repository root.

```sh
python3 verification/dyn_region.py --check
python3 verification/dyn_region.py --linker target/debug/bald-elf
```
