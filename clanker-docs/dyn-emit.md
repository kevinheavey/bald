# From Bald's dynamic writers to loader memory

The Aeneas [manifest](../verification/aeneas/control/emit.txt) selects
the production writers, x86-64 architecture table, getters and constants.
[RelaFields](../verification/aeneas/control/RelaFields.lean) follows
typed writes from the iterator and layout inputs to all three fields
of each RELA record, except those for thread-local entries of the GOT outside of the
fast path, about which [TlsRecords](../verification/aeneas/TlsRecords.lean) is. [Emit](../verification/aeneas/control/Emit.lean)
checks the generic and homogeneous TLS strides, and that `put_reloc` moves on by the size of a record.
[PltWriter](../verification/aeneas/PltWriter.lean) proves the relocations and words of the x86-64 PLT.
The form of the PLT with IBT in one section, `.ibt` and `.ibtMarked`, is no longer in Bald.

[DynamicTags](../verification/aeneas/DynamicTags.lean) proves for x86-64 and the command line of GNU ld that `entries` in
[bald-output-dyn-tags](../crates/bald-output-dyn-tags/src/lib.rs) returns exactly the tags that the layout asks for, in order, and then
zeros up to the size of the section. That covers every tag, not only the eight of the lifecycle. `write` copies this list to the file and
looks up the values of the two symbols. Aeneas doesn't translate that part.

## Verified statements

[DynEmit](../verification/DynEmit.lean) compares the
[shared expressions](../verification/DynEmitMir.lean) with independent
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

The numbered Aeneas inputs denote values already selected by the writer's
control flow, including layout addresses, indices and resolver values.
Lean evaluates the selected integer expressions and reads constructor
fields in declaration order. The lookup checks the getter, the position
in the x86-64 initializer and the referenced ELF constant. Reviewed normal-block fingerprints guard
the selected paths and unprojected branches. A fingerprint detects
source drift. It provides no proof of branch reachability or of the
layout and symbol selection that produced the inputs.

Trust extends to rustc, Charon, the Aeneas projection, the x86-64
architecture choice and eight-byte word, successful checked arithmetic,
valid Rust argument widths, enumeration and index getters, and the
little-endian POD copy contract. Signed addends use their 64-bit bit
patterns. The image theorems require agreement between the supplied
ELF bytes and the projected stores in the stated ranges. An accepted
runtime group is an explicit hypothesis. The [mixed checker](dyn-runtime-graph.md)
accepts a marked PLT addend when it locates a supported jump in the
object’s declared PLT. Execution of resolver or callback machine code
is outside these writer proofs.

Run `scripts/check-aeneas.sh /path/to/aeneas` to regenerate the
programs, check the theorems and challenge the projection with 21
mutations. They include changed shift counts, type selectors, addends,
slot locations, the initial trampoline, ranges and tag values.

With the compiled Lean modules on `LEAN_PATH`, run
`python3 verification/dyn_emit_native.py --linker target/debug/bald-elf`.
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
