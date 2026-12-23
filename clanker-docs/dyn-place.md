# Deriving section and segment addresses

[DynPlace](../verification/DynPlace.lean) takes ordered output sections
with sizes, alignments, flags, NOBITS status, RELRO membership and a
removed-label bit. A section's VMA and file offset are outputs. The
[LOAD proof](../verification/DynPlaceLoad.lean) derives group origins
from the preceding end, page separation, header reservation or explicit
VMA and LMA expressions. [Script expressions and retries](#scripts-and-restarts)
can produce those explicit addresses.

## What holds for arbitrary input lengths

* `skew_min` gives the least file offset at or above a cursor that
  matches a given address modulo the page size. `segment_start` applies
  this to shared file pages and separately padded LOADs. Both modes
  move to a fresh virtual page when the previous cursor is unaligned.
* `firstAligned`, `startsAfter` and `protection` characterize the
  section start, including the writable transition for NMAGIC and
  padding at a RELRO exit. `tlsCursor` gives the independent TLS
  NOBITS cursor. A removed label gets its address without consuming
  either stream.
* `linear` derives the exact file mapping for initialized sections.
  After ordinary NOBITS, the mapping can require more padding than
  alignment alone. `progress` preserves this invariant. `stream`
  proves pairwise non-overlap of consumed ranges and coverage by the
  final cursors. The two ranges have different exclusions. NOBITS
  consumes no file space and TLS NOBITS consumes no process memory.
* `one_sound` and `loads_sound` extend the result to an arbitrary
  list of accepted LOAD groups. For each group they prove congruence,
  64-bit limits, file size no greater than memory size, coverage of
  every live section and the physical-address delta. The groups have
  disjoint virtual and file ranges. The first group can include the ELF
  and program headers. Each declared group uses one LMA bias.
* `packed` and `disjoint_physical` show that physical-image-base
  repacking preserves physical order without overlap. `rebase_sound`
  preserves mapping under an in-range rebase. `declared_offset`
  separately proves GNU's maximum of the requested LMA and physical
  cursor, the file delta and whether a held NOBITS advances the cursor.
* [DynPlaceImage](../verification/DynPlaceImage.lean) recovers all
  eight fields from the serialized ELF64 LOAD. `tls_bytes` derives
  the [TLS template](dyn-tls-layout.md) file correspondence from a LOAD
  that contains the TLS sections and has an initialized first TLS row.
  `section_span` provides bounds on resident sections. `plt_layout`
  derives [x86-64 PLT](dyn-plt-x86.md) displacement preconditions for
  tables covered by distinct code and data LOADs in a 2 GiB window.

## Scripts and restarts

[DynPlaceScript](../verification/DynPlaceScript.lean) evaluates scalar
expression trees using the location counter, header size, current and
previous section observations, ADDR, LOADADDR, SIZEOF, ALIGNOF, ALIGN,
conditionals, extrema, unary operators and the 18 binary operators.
The semantics preserve wrapping and GNU signed versus LLD unsigned
division. `read_order` prioritizes already visited groups.
`align_min` proves minimal alignment for any positive multiple with
the addition in range. `lazy_branch` covers conditional demand.

The pass controller compares segment counts, section address pairs,
symbol values, symbol owners and COMMON placement along with header and
RELRO feedback. `stable` characterizes the Rust settlement test.
The LOADs and the other headers each have a `Reserve`, which covers a
count equal to its request, or a smaller one once it has a floor
(`Reserve.covered`). `reserve` and `two_cycle` prove the floor update
bounds the next reservation and stabilizes the request on a two-cycle.
`replay` applies to arbitrary pass measurements and checks the returned
result against the last measured pass and preceding snapshot. It also
proves that the table has room for both counts and that success clears
any required LLD header deficit. `ScriptPass` checks the Rust `covers`
and `next`, and which reserve and counts the pass gives them. With no explicit
PHDRS list, `ScriptPass.fitsTable` checks the fallback count in
the extracted plan. It takes the smaller of the request and the count
used to size the header table.

[HeaderFloor](../verification/aeneas/control/HeaderFloor.lean) recovers the
LLD and implicit-PHDRS gates and checks the strict comparison with the
smaller of actual headers and current capacity. It checks that the same
flag prevents settlement and controls the write of that minimum. With a
measured count at least as large as the old floor, `restart_headers` proves
that the new floor strictly increases on a deficit and stays within capacity.
Otherwise the old floor is preserved. Counts and the result of the PHDRS
lookup are inputs, and the checked additions must succeed.

For explicit PHDRS, `compile` evaluates each group's address expressions
before placing it. The dot advances to the end of that LOAD. A group
snapshot represents its start, LMA, memory extent and first alignment.
The environment is recomputed up to the production limit of eight passes.
`fixed` proves successful re-evaluation reproduces the complete result.
`order` and `publication` prove section order and LOAD soundness for
that result. `accepted` connects an unchanged repeated result to the
production predicate under fixed explicit headers and other feedback.
`exhausted` prevents publication when all successful passes change
the environment. There is no assumption that every program converges.

## Production comparisons

[SectionStep](../verification/aeneas/SectionStep.lean) is about the shipped
`place_label`, for any section, cursors and power-of-two page, in both overflow
modes. `placed_exactly`: the call succeeds exactly when `checked` holds, then writes
the address, load address and file offset of `row` and the cursors of `advanceState`.
Nothing else changes, and nothing at all on overflow. `placed_safely` applies
`placed` and `progress` to a call: `Coherent` cursors stay coherent, so alignment,
order and the file mapping hold along a segment. `lazy_got_boundary` covers the
words reserved before the first writable GOT slot.
[LoadLayout](../verification/aeneas/LoadLayout.lean) covers the loops over sections and
LOADs of a default layout, `plain::layout` in the same crate. The general loop in
`bald-layout-builtin-segments::layout`, for scripts and chosen addresses, has no such theorem.

Aeneas extracts the production page arithmetic and script operators.
[Segment starts](../verification/aeneas/DynPlaceRefines.lean) agree with
the model for every pair of cursors, permission masks and valid page
size, including both checked overflow exits. The [congruent offset](../verification/aeneas/DynPlaceMath.lean)
proof assumes the result fits. The [operator proofs](../verification/aeneas/DynOperators.lean)
cover both linker modes, all 18 binary operators, alignment and legality
on arbitrary words. The error model observes rejection and discards
diagnostic text.

The [placement](../verification/aeneas/control/Placement.lean) and
[script](../verification/aeneas/control/PlacementScript.lean) checks
read the surrounding decisions, operands and loop boundaries from
[15 bodies](../verification/aeneas/control/placement.txt). They compare
against [DynPlaceMir](../verification/DynPlaceMir.lean) and
[DynPlaceScriptMir](../verification/DynPlaceScriptMir.lean), and detect
seven placement and 30 script branch reversals. On a script restart the
checker follows the replacement of the section snapshot. It checks both
arguments of `keep_allocated` and all four combinations of linker mode
and region-list emptiness. Only a GNU script with a nonempty MEMORY
list carries allocation status forward. The map contents remain inputs.

| Check | Observations |
| --- | --- |
| [Production place_label](../verification/dyn_place_probe.rs) | 16,384 Rust runs including invalid alignments, overflow, restored labels, TBSS and RELRO |
| [Placement replay](../verification/DynPlaceReplay.lean) | 48 Bald links using GNU and LLD policy, separate and shared pages, RELRO, physical packing, explicit PHDRS, AT and NOLOAD. Compares every LOAD, allocated section, PT_TLS and 96 applied TP/DTP fields. Rejects 2,488 changes. |
| [Production script operators](../verification/dyn_place_script_probe.rs) | 3,600 binary operations, including signed division edge cases, and 200 alignment and legality comparisons |
| [Script replay](../verification/DynPlaceScriptReplay.lean) | 48 more links, 42 stale forward SIZEOF passes rejected and 1,920 changed fields rejected |

Both link replays read ELF64 x86-64 ET_REL files before inspecting the
linked output. For these single-object fixtures they derive the expected
order, section sizes, synthetic LLD GOT reservation when needed, TLS
alignment, group starts, physical addresses, header counts and file
positions independently of emitted addresses. Script tests pair GNU
script text with the corresponding Lean AST. The replay checks the
derived output against the result of Bald parsing and linking the text.

## Bounds on the result

The trusted projection includes rustc, mapping MIR locals to operands,
iterator and arithmetic helper contracts and the hand-written sequencing
of translated cuts. The successful arithmetic model uses natural numbers
with width checks and power-of-two masking expressed by remainders.
It does not claim a general equivalence proof for arbitrary MIR or an
exact model of partially modified state after a failing Rust call.
The general theorem takes already grouped, ordered and sized sections,
header policy, selected alignments and RELRO annotations. Some of those
inputs are derived by the [merge checks](dyn-merge.md).

The explicit script model covers absolute address computations on grouped
outputs. It assumes the parsed command tree and supplied section choices.
It does not translate arbitrary script parsing, section-relative symbol
provenance, overlapping groups, MEMORY allocation, INSERT, orphan ranking,
all RELRO packing changes, arbitrary PHDR membership, synthetic section
growth or implicit placement rotations. The general retry proof treats
pass measurements as inputs. Equality of its maps uses canonical ordering.
The default-policy and script replays exercise distinct real policies
without proving that every production policy selects those groups.

## Reproduction

Run the [Aeneas checks](aeneas.md) and the standalone image replays
from the checkout.

```sh
scripts/check-aeneas.sh /path/to/aeneas
scripts/check-relr-proof.sh --images
```
