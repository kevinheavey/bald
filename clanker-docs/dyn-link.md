# Following input references to the final ELF file

[The grouped input proof](dyn-proof.md) extends this case to multiple roots and groups of ordinary and thin archives.

The combined checker answers three questions. Which archive members
supply the live data? Which providers remain in the dependency list?
Does every selected input relocation appear at its intended place in
the output, with the correct symbol index, type and addend?

## From inputs to live sections

[DynLinkInput](../verification/DynLinkInput.lean) reads an x86-64 ELF
relocatable object and a GNU archive. It obtains global definitions
and references from the member bodies and uses [archive extraction](dyn-archive.md)
to determine membership. Two ordering decisions matter.

* An undefined reference from a section that will later be swept can
  trigger extraction. The ordered LLD path visits newly available
  definitions recursively, including references discovered in this way.
* LLD's one-pass selector follows member references depth first.
  It visits shared-library references and definitions in dynamic symbol
  table order. Asking for an extraction report uses the general engine.
  The two paths must agree on membership, member order and the position
  of each backward load. A change to any of these can move data addresses.
  The archive cache includes the positions of shared-library symbols.

`contribution` relates the routed claims in the data bucket to reachable
input sections. The checker runs [GC](dyn-gc.md), [packing](dyn-merge.md)
and [placement](dyn-place.md) and uses the offset in each defining ELF
symbol, including nonzero offsets. These decisions precede inspection
of the output. The physical check covers file and virtual positions,
size, flags, alignment and every byte of the data payload.

## Libraries, symbols and versions

[DynDemand](../verification/DynDemand.lean) distinguishes early GNU
demand from LLD's live references with GC enabled. A forced reference
can retain a provider without a relocation. A weak undefined symbol
alone cannot. A regular definition, including a weak definition, or a
script assignment can satisfy a name before searching DSOs. The harness
also exercises COMMON competing with strong shared data.

`witness` identifies a reachable source and a concrete relocation.
`use_iff` characterizes the inputs which mark a provider used.
`verified` checks the exact ordered DT_NEEDED list, including uniqueness
and a cause for every retained provider under `--as-needed`.
[DynPublish](../verification/DynPublish.lean) derives the distinct live
imports. GNU mode assigns slots by first live relocation. LLD mode uses
the order of insertion from the symbol tables. A declaration can precede
its first use, so the same imports may receive different indices. For
each import it checks the type, the selected version and provider,
the requirement and the actual mapped version words. All this is checked
against the same file as the data and relocations.

## No missing or extra records

[DynLink](../verification/DynLink.lean) combines [backend selection](dyn-backend.md),
[stable ordering](dyn-order.md) and the [wire proof](dyn-wire.md). For
any supported architecture and any finite per-file lists of modeled
sites, the four producer lanes and final ordering give a permutation of
the selected records. Duplicate records keep their multiplicities.
Successful publication gives an exact physical decoding at each ordinal.

[DynComplete](../verification/DynComplete.lean) starts one step earlier.
`present` identifies all RELA entries targeting a selected slot.
`emitted` proves each accepted entry produces either a relative record
or an absolute symbolic record. `published` establishes the count and
permutation from those input references through ELF decoding.
`versioned` additionally relates each import's physical symbol type to
the result of the [nested Rust model](dyn-rust.md) under its contracts.

## Scope

The combined image theorems establish properties of accepted checks.
They do not prove that every Bald invocation succeeds or passes.
The data path covers ordinary, file-backed, writable x86-64 shared
object data with R_X86_64_64, hidden strong targets or default-visible
strong imports. It uses 4 KiB pages and a fixed header and RELRO
layout, with optional explicit data VMA. It reads one root and one
indexed short-name archive and assumes the tested direct-library order.
It skips the index payload. The separate archive proof covers additional
group and COMMON cases. The demand checker receives the assigned names
and prepared DSO views. The versioned path uses one public data export.
The image envelope, unrelated sections and absolute script expressions
are outside this particular comparison. The broader feature proofs have
their own domains. No theorem here claims equivalence for every Rust
scanner, script, target and backend in combination.

## Reproduction

Run the following from the checkout with the Lean modules built on
`LEAN_PATH`.

```sh
python3 verification/dyn_link.py --linker target/debug/bald-elf
python3 verification/dyn_demand.py --linker target/debug/bald-elf
python3 verification/dyn_publish.py --linker target/debug/bald-elf
```

| Replay | Links | Compared | Changes rejected |
| --- | ---: | --- | ---: |
| [Archive and layout](../verification/dyn_link.py) | 72 | 768 selected objects and 816 relative records | 648 |
| [Provider use](../verification/dyn_demand.py) | 96 | 572 DT_NEEDED entries | 192 |
| [Versioned publication](../verification/dyn_publish.py) | 64 | 576 records, including five symbolic sites and four relative sites per file | 256 |

The negative checks include input symbol values and addends, data and
relocation bytes, provider order, retention policy and exchanged version
words that still parse as valid ELF.
