# Mixed dynamic relocation across Bald ELF targets

The mixed loader uses one absolute address space per group. A single
executable can receive a versioned COPY, access a TLS variable, call an
IFUNC through a lazy PLT and share state with constructor code. The test
matrix exercises those interactions on each applicable ABI.

| Evidence | ABIs | What is checked |
| --- | ---: | --- |
| [Lean proof](../verification/DynParityProof.lean) | All admitted graphs | Source bytes, lookup, lowering, memory effects, histories and lifecycle order |
| [Bald file replay](../verification/dyn_parity.py) | 21 | A separate executable and shared object per ABI, including IE and GD TLS, initialized data, zero fill and callback arrays |
| [Live glibc comparison](../verification/dyn_parity_live.py) | 18 | 54 executions across lazy, immediate and uncached binding with two calls each |

## What the theorems say

[DynParity](../verification/DynParity.lean) uses the
[portable decoder](dyn-portable.md) at the file's own width and byte
order. It accepts a named, zero-bias ET_EXEC main image as well as ET_DYN.
In mixed mode the decoder recognizes TLS and IFUNC symbols, a main
image's COPY definition carrying a version requirement and an undefined
function import carrying a mapped PLT address. That import remains
undefined during symbol lookup. The ordinary portable interface keeps
its earlier admission rules.

[DynParityGroup](../verification/DynParityGroup.lean) decodes every
ordinary and PLT record, retaining the table ordinal and symbol index.
It checks mapping bounds and rejects duplicate or overlapping destination
reservations. Provider data comes from startup relocation before the COPY
pass. TLS initialization then reads the relocated image and appends zeros
through the end of PT_TLS. Calls use absolute slot addresses. The loader
distinguishes scalar slots, PowerPC64 ELFv1 function descriptors and
SPARC64 executable jump slots.

The following results live in `Relr.Dynamic.Parity`.

* `linked` proves breadth-first reachability, matching ABI, separation and
  named version requirements. `parsed`, `wire_exact` and `effects` give both
  directions between input records and scheduled jobs. `actual` and
  `frame` establish exact result bytes and preservation elsewhere.
* `copy_exact` proves version-aware source selection outside the executable
  and transfer of the smaller symbol size. `suffix` protects unused
  destination bytes. `frozen` fixes the provider snapshot across calls.
* `decoded_word`, `displacement`, `tpoff_exact`, `gd_pair` and
  `tls_descriptor` connect target-order bytes to TP-relative addresses,
  module identifiers, biased DTV offsets and static descriptors. ARM
  places the argument before the entry pointer. `tls_exact` covers the
  entire installed block.
* `call_selection`, `route` and `invoke_exact` recover the selected
  definition and direct or resolver route. `demand_exact`, `repeated` and
  `jump_bound` distinguish the first cached answer, immediate binding and
  a fresh uncached answer. `stable` preserves every job with unchanged
  binding decisions. `call_frame` preserves each byte outside the old and
  new slot footprints for a single demand.
* `array_exact` reads callback words from the relocated group.
  `schedule_exact` proves dependency order up to cycles, coverage and
  executable targets, including the code pointer in an ELFv1 descriptor.
  `prepared` combines physical lowering, TLS, callback order and
  reference-counted activation periods for a successful admission.

These are conditional results about the executable Lean model. The
caller supplies source files, load biases, TLS module IDs and placements,
the thread pointer, descriptor entry and resolver answers. The proofs
assume the modeled memory and lifecycle interfaces. They do not verify
arbitrary resolver or constructor bodies, glibc code, CPU execution,
cache coherence, page-protection changes or races. The graph model
handles the REL and RELA operations decoded here. Other verification
layers address packed RELR, search paths, dynamic TLS allocation and
concurrency separately.

## Physical mixed records on 21 ABIs

[The Rust probe](../verification/dyn_parity_probe.rs) obtains ABI
parameters from the production linker crates. The driver synthesizes
target-endian ET_REL inputs and asks Bald to link both files.
[The replay](../verification/DynParityReplay.lean) independently checks
the opcode table, decodes the outputs and follows the resulting writes.
The input instruction fields here exist to request specific relocations.
Guest execution uses a separate program below.

Every pair exercises versioned COPY with a self-pointer preempted to the
main image, initial-exec TPOFF, a DTPMOD and DTPOFF pair, a relocated
pointer in .tdata, .tbss, preinit, init and fini. The 18 ABIs with
IRELATIVE also use a hidden resolver and a named IFUNC. PowerPC64 ELFv1
uses both scalar IRELATIVE and JMP_IREL. SH-4 in either byte order and
m68k have no IRELATIVE code in Bald and exercise ordinary functions.
All 12 variants with TLSDESC opcodes exercise a physical descriptor.
The replay also rejects damaged relocation records, missing or aliased
TLS placements, a missing descriptor entry, an unmapped preinit callback
and invocation of a COPY site.

## Live startup on 18 glibc targets

The live test compiles freestanding C and tiny startup stubs. Bald links
both the executable and the versioned provider. The observer obtains the
actual bias from DT_DEBUG and records the thread pointer, TLS variable
address and contents, COPY bytes, call results and the PLT entry before
and after the first call. It mutates the executable copy between startup
and dispatch. The implementation reads the changed value via the
provider's reference and incorporates constructor state and a resolver
counter in its return value. With LD_BIND_NOT the second IFUNC call must
advance the counter. The other two modes must reuse the first answer.

[DynParityLive](../verification/DynParityLive.lean) reopens those same
files. It supplies the observed bias, TP and block address and models
the resolver's result using the provider's implementation symbol.
It compares the runtime bytes to the Lean snapshots, including all three
ELFv1 descriptor words and all 32 bytes of the small SPARC64 PLT entry.
Fifteen live targets exercise IFUNC. The other three use the ordinary
fallback described above.

All 18 executables read the actual variable via initial-exec TLS. A second
object in each provider reserves a word in .tdata before that variable
and requests a general-dynamic TLS pair. The driver reads the loader's
DTPMOD and DTPOFF words from the provider. Lean checks the module ID
and the symbol's nonzero offset after accounting for the ABI's DTV bias.
The provider is the only TLS module and receives ID 1.

Seven loaders also install real TLSDESC pairs. These are x86-64, i386,
ARM and AArch64 in both byte orders, and LoongArch64. The comparator
takes the descriptor resolver pointer from the observation and checks
its presence, the argument against the independent TP-relative calculation
and the ABI-specific order of the two words. The installed glibc 2.41
RISC-V loaders lack a TLSDESC case in their machine relocation dispatcher.
The [bare-metal tests](dyn-guest.md) also run these two targets with
actual descriptor calls on Spike.
The general-dynamic and descriptor inputs request relocation records only.
The driver reads the relocated slots directly. It does not call
`__tls_get_addr` or execute the descriptor resolver.

Use the [portable sysroot setup](dyn-portable.md) for the first 13
targets and the [additional guest loaders](dyn-guest.md) for AArch64 BE,
ARM BE8, PowerPC64 BE ELFv2, SH-4 BE and RISC-V 32 LE. m68k uses its
cross assembler for the Linux thread pointer helper. i386 uses an
executable base of 0x8048000 to leave room for the emulator's loader.
The three targets outside this glibc matrix are LoongArch32 and the
two big-endian RISC-V variants. Their additional guest execution uses
the separate freestanding harness.

Run from the repository root with the proof modules on LEAN_PATH.
Omitting `--rtld` selects the 13-target portable loader set.

```sh
python3 verification/dyn_parity.py --linker target/debug/bald-elf
python3 verification/dyn_parity_live.py --linker target/debug/bald-elf \
  --clang "$CLANG" --sysroots "$BALD_GUEST_SYSROOTS" --rtld "$BALD_GUEST_RTLD"
```
