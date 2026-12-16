# From Bald's dynamic writers to loader memory

[The translator](../verification/dyn_emit.py) reads dev MIR from the
production crates `bald-output-dyn-records`, `bald-output-dyn-relocs`,
`bald-output-plt` and `bald-output-dyn-tables`. It follows the reaching
definitions at 20 successful x86-64 RELA construction paths and the
eight lifecycle tag pushes. It extracts both PLT writers' initial GOT
stores, the generic RELA store width and cursor increment. It checks
the PLT and homogeneous TLS strides against the generic writer.

## Verified statements

[DynEmit](../verification/DynEmit.lean) compares the
[generated expressions](../verification/DynEmitMir.lean) with independent
ABI equations. The cases include the COPY constructor shared by primary
and alias records, IRELATIVE for IPLT, GOT and input addresses,
JUMP_SLOT for classic and IBT entries with and without marking, and
TPOFF64, DTPOFF64, DTPMOD64 and TLSDESC. The TLS cases include
local and symbolic paths, the second word of a general-dynamic pair,
and the specialized contiguous initial-exec writer.

* `Emit.exactStores` covers arbitrary finite sequences of successful
  constructor invocations. Each record occupies exactly 24 bytes. The
  final cursor equals the initial offset plus the total byte count.
* `Emit.relocations` reopens any row with the ELF reader's actual word
  predicate. It accounts for the full high 32 bits of the symbol index,
  low 32 bits of the type, and all 64 addend bits. Earlier file bytes
  are arbitrary. Later writes must be disjoint from this run.
* `Emit.lazyStartup` shows that the generated initial slot maps to the
  lazy loader's implicit addend. The classic PLT points to the push
  instruction. The IBT variant points to the PLT header.
* `Emit.lifecycle` recovers all eight tag lookups for every combination
  of present and absent direct callbacks and callback arrays.

[DynEmitRuntime](../verification/DynEmitRuntime.lean) connects these
records to the mixed loader. `Emit.emittedEffects` takes a mapped
DT_RELA or DT_JMPREL table of an accepted runtime group and a run of
emitted rows anywhere inside it. The proof derives the runtime reader's
separate 32-bit type and index reads from the writer's 64-bit word,
locates the run among any preceding RELR and RELA entries, and applies
`Runtime.complete`. Each emitted row has a cell at the corresponding
ordinal. The loader lowers the requested fields to that cell's action,
and every call history yields its specified content at the biased site.
The caller supplies no decoded records or lowering outcomes.

`Emit.emittedCallbacks` starts at the full physical PT_DYNAMIC byte
sequence, including unrelated entries and padding. With a terminating
null entry and the hook tags confined to the generated run, it recovers
the object's parsed directory and derives the callback lists for every
successful runtime callback read. Array elements come from relocated
memory. Direct callbacks receive the image bias. The fini array runs
in reverse before the direct finalizer.

## Evidence and scope

The numbered MIR inputs denote values already selected by the writer's
control flow, including layout addresses, indices and resolver values.
The translator follows integer expressions from those inputs, reads
ABI field order from the Rust declarations, and looks up constants via
the x86-64 architecture table. Reviewed normal-block fingerprints guard
the selected paths and unprojected branches. A fingerprint detects
source drift. It provides no proof of branch reachability or of the
layout and symbol selection that produced the inputs.

Trust extends to rustc, the MIR projection, successful checked arithmetic,
valid Rust argument widths, enumeration and index getters, and the
little-endian POD copy contract. Signed addends use their 64-bit bit
patterns. The image theorems require agreement between the supplied
ELF bytes and the projected stores in the stated ranges. An accepted
runtime group is an explicit hypothesis. The [mixed checker](dyn-runtime-graph.md)
accepts a marked PLT addend when it locates a supported jump in the
object’s declared PLT. Execution of resolver or callback machine code
is outside these writer proofs.

Run `python3 verification/dyn_emit.py --check` to rebuild all four MIR
inputs, compare generated Lean, and challenge the projection with 21
mutations. They include changed shift counts, type selectors, addends,
slot locations, the initial trampoline, ranges and tag values.

With the compiled Lean modules on `LEAN_PATH`, run
`python3 verification/dyn_emit.py --linker target/debug/bald-elf`.
The fixture links a consumer with local and imported IFUNCs, imported
TLS, copied data and all eight hook tags. The
[Lean replay](../verification/DynEmitReplay.lean) receives section
addresses and sizes and independent symbol-table values. It predicts
232 bytes checked against the linked file, covering complete RELA
tables with four records, an initial lazy GOT slot, and the eight
lifecycle entries. These checks run in the dynamic proof suite.

[The control-flow and file proofs](dyn-flow.md) connect these constructors
to GOT insertion, writer routing, physical byte updates and a checked
file. They include executable reference decoding and versioned dynamic
symbols for the TLS fixtures.
