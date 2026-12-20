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
| ELF64 RELA | Remaining 11 host targets | 24 | 32 and 32 |

## Production boundary

[The target proofs](../verification/aeneas/DynTargetsRefines.lean)
compare the Aeneas translations of the architecture methods and dynamic
relocation accessors with [the wire contract](../verification/DynWireMir.lean)
for every Rust enum constructor. They cover machine number, width, byte
order, REL versus RELA, record size, relocation numbers and DTV bias.
The parity fixtures supply the canonical flags. The jump-slot shape is an
ABI input.

The x32 ABI uses machine number 62 and the x86-64 instruction set.
Its addresses occupy four bytes, GOT slots occupy eight bytes and
ELF32 RELA records occupy twelve bytes. `got_width` covers every Rust
architecture and `x32_codes` checks the x32 relocation accessors.
The 21-target loader and native probe corpus above remains separate.

AMDGPU HSA has a separate device layout. The extracted `formats` and
`device_codes` proofs cover its ELF64 little-endian RELA records,
machine number 224, relative type 13, absolute and global type 3 and
absence of a PLT.

[The conversion proofs](../verification/aeneas/DynWireRefines.lean)
start from the extracted implementations of `TryFrom<&Rela>` for
`Rel32` and `Rela32`. For arbitrary staging records, `narrowRel` and
`narrowRela` prove that Rust returns the specified words or names the
first invalid field. This includes the signed cast of high unsigned
addends and the closure that annotates offset errors.
[The stride proof](../verification/aeneas/DynRecordSize.lean) establishes
that the swapper sums field widths whenever their sum fits in `usize`.

[Writer checks](../verification/aeneas/control/Wire.lean) follow the
compiled branches, copies, cursor increments and delayed addend stores.
[Byte-order checks](../verification/aeneas/control/WireSwap.lean) compare
the compiler's record layouts with the field tables, follow ordinary
dynamic and PLT section selection and check the word-reversal path.
The [manifest](../verification/aeneas/control/wire.txt) selects those
bodies and the [emission checks](../verification/aeneas/control/Emit.lean)
also cover the jump-slot constructor and the wide fast path.

## Theorems

All results below are in `Relr.Dynamic.Wire`.

* `abi` checks the class, byte order, canonical flags, relocation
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

The functional proofs depend on rustc, Charon, Aeneas and the standard
library models. The caller checks observe control flow and selected
operands. They assume valid slice copies, POD bytes on the little-endian
64-bit host and the library operations implementing per-word swaps.
Capacity and cursor faults model assertion boundaries for a valid initial
cursor. A failed link need not run its endian pass or publish a file.
The reader bridge assumes publication of the checked section range.
Packed RELR and Android compressed relocation streams use different sinks.

## Reproduction

Run the Aeneas checks and the standalone image suite from the workspace.

```sh
scripts/check-aeneas.sh /path/to/aeneas
scripts/check-relr-proof.sh --images
```

[The native check](../verification/dyn_wire_native.py) links
[a Rust probe](../verification/dyn_wire_probe.rs) against the production
crates. [The comparator](../verification/DynWireReplay.lean) checks 1,323
cases across 21 targets, seven offset and info pairs and nine signed
addends. It compares the error category, final cursor and all 32 bytes
including the untouched sentinels around an unaligned record. Big-endian
cases run the real output swapper.
