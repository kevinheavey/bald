# From Bald's x86-64 PLT writer to the dispatch instructions

[The scratch proof](dyn-scratch.md) extends the file-backed writer
to omitted classic sections and checks split IBT guards.

The production linker emits two ordinary x86-64 layouts. In a classic
PLT the first six bytes of each entry jump through the GOT slot. A
cold slot points back to the next instruction, which pushes the
relocation number. With IBT the callable entry is in `.plt.sec` and the
lazy landing pad is in `.plt`. Both start with ENDBR64. In either layout,
the lazy code jumps back to PLT0, which pushes the link map and jumps
through the loader's resolver word.

## Projection of the Rust writers

[Aeneas](../verification/aeneas/control/emit.txt) exports typed writes from
`bald-output-dyn-tables` and checks the complete normal block graphs
for the [classic writer and reach test](../crates/bald-output-dyn-tables/src/plt.rs)
and [split IBT writer](../crates/bald-output-dyn-tables/src/plt/split_ibt.rs).
[Production layout](../crates/bald-layout-dyn-plt/src/lib.rs) selects
split IBT for x86 with landing pads. Its two sections have different
base addresses. The separate single-section IBT helper projected by
[DynEmit](../verification/DynEmit.lean) is not the writer used here.

[Lean](../verification/aeneas/control/Plt.lean) reads the literal opcode stores, array templates,
patch offsets, little-endian operand expressions and output locations.
It checks adjacency before coalescing the classic partial stores. It
recovers split IBT's Rela fields directly and uses the existing
`Emit.Mir.fields` projection of `jump_slot` for classic entries.
[DynPltX86Mir](../verification/DynPltX86Mir.lean) records the shared
contract. The layout, dynamic symbol indices and symbol enumeration
order are inputs. The projection assumes successful indexing and
checked arithmetic, untruncated offsets on a 64-bit host, and the
contracts of the little-endian, POD copy and iterator operations.

The classic and single-section IBT writers pass a mutable relocation
offset to `put_reloc`. The caller checks follow that borrow and the
record argument, and check that each symbol produces one call. On a
successful write, `relOffsets` derives the cursor after any number of
iterations from the section offset and extracted increment. The step
is 24 bytes for ELF64 and 12 for x32, where the increment comes from
the successful return value of `put_reloc32`. The instruction and
file-image results below still concern the ordinary ELF64 layouts.

Graph hashes detect changes outside the translated expressions.
Trust extends to rustc, Charon, Aeneas and the named operand cuts.
The PLT ordinal fits u32 and the header assumes the reserved GOT
words have representable addresses.

## Theorems

[DynPltX86](../verification/DynPltX86.lean) decodes the emitted bytes
independently of the operand expressions. The results apply at any
ordinal below the chosen table size, for both values of `-z mark-plt`.

* `row` identifies the lazy word and all three Rela fields. The target is
  GOT slot `3+i`. A marked addend identifies the indirect jump, including
  the four-byte skip past ENDBR64 on a split entry.
* `locations` recovers all output destinations. Virtual addresses and
  file offsets are separate inputs.
* `reach` derives the signed 32-bit bounds for both PLT0 operands, the
  per-slot jump and the backward branch. It also bounds the pushed index
  below 2^31. Its hypotheses use the section extremes checked by the
  Rust reach test and disjoint PLT and GOT ranges.
* `displacement` proves signed decoding in both directions under a common
  load bias. `plt0`, `jump` and `push` then recover both reserved addresses,
  the correct GOT slot, the relocation index and the address of PLT0.

[DynPltX86Image](../verification/DynPltX86Image.lean) lifts the result
to complete physical files. `offsets` connects the write queue to the
extracted destinations. `emission` accepts any symbol list with bounded,
nonconflicting writes, with the two zero-initialized loader words kept
clear. It proves successful byte-store commitment, a match for every
row, and preservation of all bytes outside the writes. `dispatch_exact`
applies either to this constructed image or to independently checked
file bytes. For every row and supplied runtime word memory, a slot
containing the rebased landing address enters the resolver with
`link_map :: i :: oldStack`. A different slot value transfers control
to that value with the old stack unchanged.

The dispatch model uses mathematical addresses and assumes valid
runtime mappings with no address wraparound. It covers the ordinary
fully file-backed x86-64 classic and split IBT paths. Retpoline stubs,
NOBITS fallback stores, TLS descriptor veneers, loader rewriting,
target execution and CET enforcement are outside this result.

## Reproduction

With the verification modules on LEAN_PATH, run from the checkout.

```sh
scripts/check-aeneas.sh /path/to/aeneas
python3 verification/dyn_plt_x86_native.py --linker target/debug/bald-elf
```

The first command checks the proofs and tests eight operand mutations
through the projector independently of the graph pins. The second uses
the GNU flavor of Bald to build 16 DSOs with 1, 2, 29 and 257 imported
functions in all four mark and IBT combinations. The driver obtains
symbol indices by name, checks section sizes and dynamic tags, and
sends the linked files and layout to [the Lean replay](../verification/DynPltX86Replay.lean).
It checks 1,156 slots and 2,312 cold or bound dispatches. The 192
rejection controls flip bits in code, loader words, lazy slots and
relocations. Four additional links use scripts to put the GOT out of reach
above and below the classic and split code. The driver requires Bald's
PC32 range diagnostic in each case. These are linker image comparisons
and modeled transfers.
The checks require no live dynamic loader.

## Retpoline and TLS descriptor stubs

[DynPltExtra](../verification/DynPltExtra.lean) specifies an additional
byte contract for the eager and lazy x86-64 retpolines in
[bald-x86-retpoline](../crates/bald-x86-retpoline/src/lib.rs) and
[the GNU TLS resolver](../crates/bald-output-dyn-tables/src/plt/tlsdesc.rs).
These encodings are specified manually and compared with actual files.
The ordinary writer's Aeneas projection above has a separate scope.

The proof reads the signed displacements out of the byte lists. Given
representable displacements and an index below 2³¹, it recovers the GOT
slot, call destination, spin loop, pushed index and header destination.
The modeled tail replaces the extra return address with the contents
of R11 and returns. `eager` and `lazyCall` prove the resulting destination
and stack for arbitrary initial stacks and GOT memory. A cold transfer
adds the link map and index. `descriptorCall` recovers the link map and
descriptor resolver while preserving the RAX argument. These statements
use the specified opcode templates and their modeled stack effects.
They make no claim about speculative execution.

[The file replay](../verification/DynPltExtraReplay.lean) reads section
locations, dynamic tags, relocation records, code and slots from 20 Bald
images. Ten LLD-mode links supply 428 retpoline entries. Ten GNU-mode
links supply TLS descriptor stubs with and without split IBT.
The replay checks the signed ranges and 120 deliberate corruptions.
Run `python3 verification/dyn_plt_extra.py --linker target/debug/bald-elf`
after compiling DynPltExtra and DynFlowInput.
