# Dynamic relocation records from Rust to the ELF reader

[Backend selection](dyn-backend.md) and [stable ordering](dyn-order.md)
supply streams to this proof. [The combined check](dyn-link.md) compares
the physical table with the result of both stages.

[DynWire](../verification/DynWire.lean) proves the ordinary dynamic
relocation writer's record format, range decisions and ordering for
arbitrary finite input streams. Its reader is
[Parity.decode](../verification/DynParity.lean), which obtains an index
and an ABI row from the mapped file's actual bytes.

| Record | Targets | Bytes | Symbol and type bits |
| --- | --- | ---: | --- |
| ELF32 REL | i386 and both ARM variants | 8 | 24 and 8 |
| ELF32 RELA | RISC-V 32 and SH-4 in both byte orders, LoongArch32, PowerPC32 and m68k | 12 | 24 and 8 |
| ELF64 RELA | Remaining 11 Bald targets | 24 | 32 and 32 |

## Production boundary

[The translator](../verification/dyn_wire.py) compiles six workspace crates
with the locked Cargo graph. It reads the normal rustc dev MIR for the two
writer entry points, `RelocationLayout::put` and `put_reloc`, the packed
record conversions in `bald-elf-abi`, the jump-slot constructor, delayed REL
addend handling, architecture dispatch and the dynamic table swap path.
Pinned graph digests bind the translation to the reviewed control flow,
including errors. A graph change requires a new review. Rewriting
the generated module alone cannot bypass the graph checks.

The translator executes the MIR switches for class, REL versus RELA and
byte order using the real Rust enum discriminants. It checks coverage
against every variant, checks packed field order and swap widths and
extracts symbol shifts, masks, bounds, byte counts and cursor increments.
A linked Rust probe supplies machine and dynamic relocation numbers and
checks the record size and format for each architecture.
[DynWireMir](../verification/DynWireMir.lean) contains the resulting
expressions. The canonical flags for each ABI come from the
[parity probe](../verification/dyn_parity_probe.rs). The descriptor and
instruction slot conventions are explicit ABI inputs.

## Theorems

All results below are in `Relr.Dynamic.Wire`.

* `abi` checks the generated class, byte order, canonical flags, relocation
  codes, DTV bias and stride against the independent loader tables.
  `jump` recovers the incoming symbol, machine-specific JUMP_SLOT, offset
  and addend from the PLT constructor.
* `acceptance` characterizes narrowing for arbitrary records. ELF32 rejects
  an oversized symbol, type or offset. The explicit ELF32 addend range is
  −2³¹ through 2³²−1, including high unsigned addresses. `encoding`,
  `unpack` and `bounded` recover the fields and their representability.
* `writable` includes cursor and destination checks. `stream` gives the
  exact prefix and residual execution, `complete` the final cursor and
  `rejected` the stores surviving a first failure. `exactStores` proves
  each store starts at the preceding end and has exactly the right bytes.
  These records are in final target order. The model combines the native
  POD copy with the output byte-order pass.
* `ordinal` isolates any emitted row. `publication` and `records` read the
  fields back with the mixed loader after arbitrary disjoint later writes.
  `table` proves an accepted table of the published size has exactly the
  expected number of requests, with every field, ordinal and table selector
  accounted for.
* `delayed` covers the i386 PC32 zero-addend exception and the i386
  descriptor's second-word argument. `implicit` proves that an in-range
  delayed store publishes the low 32 bits in target order and that a short
  destination remains unchanged.

The input boundary is a stream of already selected Rust `Rela` records
with u64 offsets and info and i64 addends. The order is the order offered
to the writer. [DynFlow](dyn-flow.md) and [DynEmit](dyn-emit.md) address
upstream x86-64 choices. Cross-target instruction selection, section
placement, sort policy and the target flag merger lie outside this
proof. REL patch locations come from the address mapping and require
representable host offsets.

The translator, rustc, POD layout, little-endian 64-bit host, successful
slice copies and the library operations implementing per-word swaps are
trusted. The translation projects the reviewed control skeleton and
individual expressions. It does not formalize arbitrary Rust MIR.
Capacity and cursor faults model assertion boundaries for a valid initial
cursor. A failed link need not run its endian pass or publish a file.
The reader bridge assumes publication of the checked section range.
Packed RELR and Android compressed relocation streams use different sinks.

## Reproduction

Build `DynWireMir` and `DynWire` after `DynParityProof` and `DynWriter`.
With the modules on LEAN_PATH, run the following command from the workspace.

```sh
python3 verification/dyn_wire.py --replay
```

The default command checks regeneration. `--write` updates the generated
module after review. `--replay` additionally links
[a Rust probe](../verification/dyn_wire_probe.rs) against the production
crates. [The comparator](../verification/DynWireReplay.lean) checks 1,323
cases across 21 targets, seven offset and info pairs and nine signed
addends. It compares the error category, final cursor and all 32 bytes
including the untouched sentinels around an unaligned record. Big-endian
cases run the real output swapper.
