# Repeated x86-64 TLS references

[DynTlsUse](../verification/DynTlsUse.lean) extends the
[ET_REL consumer check](dyn-flow.md) to arbitrary multiplicity of each
imported TLS name. Its independent replay reconstructs every site and
all relocation rows from the consumer object, output layout and flavor.

## Which references share a slot?

The [x86-64 scanner](../crates/bald-reloc-scan-x86-64/src/lib.rs)
issues initial-exec (IE) and descriptor demands. The
[dynamic scan](../crates/bald-layout-dyn-scan/src/lib.rs) selects a
[second scan](../crates/bald-reloc-scan-x86-64/src/tls_models.rs)
for GNU shared links with mixed demands. The Lean function `key` computes
the effective model from the whole stream, including IE uses that appear
after a descriptor.

| Consumer | Repeated IE | Repeated descriptor | Same name with both |
| --- | --- | --- | --- |
| LLD executable | one IE slot | one IE slot | one IE slot |
| LLD shared | one IE slot | one descriptor | one slot of each kind |
| GNU shared | one IE slot | one descriptor | one IE slot |

The GNU replay covers links where all descriptors become IE. GNU puts
retained descriptor relocations in a separate PLT relocation table, outside
this consumer check. The allocation theorems apply to arbitrary lists of
demands for both flavors.

A name gets a single dynamic symbol in first occurrence order. GOT slots
follow the first occurrence of each effective name and model pair. A
descriptor takes 16 bytes and IE takes eight. Dynamic relocations group
these slots by symbol, preserving the slot order within each group. For
example, shared LLD references to descriptor A, IE B, IE A and descriptor
A again use offsets 0, 16, 24 and 0. The output rows target offsets
0, 24 and 16 in that order.

## Guarantees

In `Relr.Dynamic.Flow.Input.Repeated` the theorems `inventory`,
`allocatedUse`, `separate` and `sharing` prove uniqueness, coverage,
bounds, non-overlap and both directions of the sharing rules.
`exactInput` reconstructs the entire input relocation stream, including
the paired descriptor calls. `provenance` connects each use to its
physical symbol string, input and output opcodes, unique dynamic symbol,
RIP target and retained call or relaxed NOP. `publication` gives each
use the runtime action and memory contents of the cell at that GOT address
for every resolution history. Repeated uses of the same key index the
same cell. These file guarantees follow from successful `verify`.

The checker overwrites the full text, GOT, data, dynamic relocation table
and imported prefixes of the dynamic strings and symbols. `independent`
proves the initial contents of those six regions cannot affect the output
for fixed boundaries and remaining bytes. The body of the proof reuses
the verified relocation writer and loader. The high-level allocation
policy is a Lean model tested on real Bald links. It does not establish
that every Rust invocation follows that policy.

## Reproduction

Compile `DynTlsUse` after `DynFlowInput`, then run

```sh
python3 verification/dyn_tls_use.py --linker target/debug/bald-elf
```

The [driver](../verification/dyn_tls_use.py) assembles objects and links
22 consumers, including reversed repeats at 63, 64 and 65 names, both
orders of mixed references, lazy and immediate binding, and preceding
relative relocations. It runs each linked image through glibc, checking
the value at every access. The [Lean replay](../verification/DynTlsUseReplay.lean)
receives the two linked files, the consumer object and the linker flavor
from the directory suffix. It checks 1,519 input relocations, 1,203 uses,
595 names, 696 slots and 208 relaxations. It rejects 346 byte edits and
11 wrong flavor choices.

This checker retains the consumer object's x86-64 ELF64 MOV, LEA and
descriptor call sequence, undefined global TLS symbols, 4 KiB layout,
optional single relative data pointer and linked provider assumptions of
`DynFlowInput`. It covers a single input text section and a contiguous
TLS run in `.rela.dyn`. Other payloads and the output file envelope remain
inputs.
