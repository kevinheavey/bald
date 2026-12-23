# x86-64 TLS in the Lean reference linker

## Local-exec access

The static front end selects the [runtime image builder](../verification/LinkReferenceRuntimeImage.lean)
when an object or archive contains SHF_TLS or STT_TLS. Use `--runtime`
to request that builder explicitly. It uses the same archive ordering,
symbol resolution, section GC and byte writer as the ordinary reference
link. Use `--check` with the same inputs to validate its directory and
live fields. Use `--audit` or `--audit-stripped`
to check independently linked executables, including their
[frame indexes](link-unwind.md#auditing-static-runtime-images).

Without a script, [the TLS planner](../verification/LinkReferenceTls.lean) places live
`.tdata` contributions before `.tbss`, preserving input order within
each group. It aligns each contribution within a single writable load.
The [shared section walk](dyn-tls-layout.md) derives PT_TLS and the
variant-II thread pointer. Both PT_TLS and its PT_LOAD start at aligned
file offsets and virtual addresses, even when a later contribution
requires alignment larger than the page size. A module containing
only NOBITS uses offset zero and no file space. If GC removes every
TLS contribution there is no PT_TLS.

With `-T`, the [runtime script adapter](../verification/LinkReferenceScriptRuntime.lean)
uses the ordinary selector, alignment, padding and LOAD rules. For example,
an initialized block can start four bytes into an alignment unit.

```ld
SECTIONS {
  . = 0x410000 + SIZEOF_HEADERS;
  .boot : { *(.text*) }
  .data 0x420000 : { *(.data*) }
  .tdata 0x421004 : { *(SORT_BY_NAME(.tdata*)) }
  .tbss : { *(.tbss*) }
  .bss 0x430000 : { *(.bss*) }
}
```

Each output must have uniform TLS and storage attributes. One PT_TLS
covers the template. Ordinary data cannot interrupt it. All initialized
TLS sections must share one linear translation from address to file
offset. The template may start at a nonzero residue modulo its alignment.
A whole-page file adjustment preserves this residue for alignments
above a page. The [proofs](../verification/LinkReferenceScriptRuntimeProofs.lean)
recover the count used by `SIZEOF_HEADERS` from the bytes of the executable
and relate the per-input file and zero-fill ranges to the emitted
PT_LOAD and PT_TLS. The [tests](../verification/link_reference_script_tls.py)
execute two independent blocks using Lean, GNU ld and Bald in GNU mode.

The executable publishes STT_TLS values relative to the start of the
template. For R_X86_64_TPOFF32 and R_X86_64_TPOFF64, the field is the
template address of the winning definition plus the signed addend minus
the rounded thread pointer. The signed writer rejects a 32-bit overflow.
Size relocations retain the symbol size. TLS declarations must agree
with the selected definition. A declaration of `_GLOBAL_OFFSET_TABLE_`
from GNU as needs no definition when local-exec code has no GOT use.

[The proofs](../verification/LinkReferenceTlsProofs.lean) establish
packing order, separation, linear file placement and zero fill.
For nonempty live TLS contributions with power-of-two alignment,
`header_alignment` establishes both segment alignments in memory
and in the file. For a lowered live field, `local_exec` reads the
emitted bytes and establishes the address obtained by adding a thread's
TP, modulo 2^64. `Runtime.Image.correct` establishes the planned directory
and field contract. `Runtime.link_correct` proves that a successful
runtime link passes the checker. These results do not prove the runtime
input decoder, the kernel or the machine code that installs FS.

## Auditing a different TLS layout

The [static audit](../verification/LinkReferenceTlsAudit.lean) reads
PT_TLS and derives the candidate TP from the aligned end of its memory
extent. Each selected contribution must fit at its own alignment.
The template must report the maximum alignment of the selected
inputs and their scripted outputs. The [alignment theorem](../verification/LinkReferenceTlsAuditProofs.lean)
derives this from replay even for an executable with no section table.
The script test raises a 4-byte initializer to 16 KiB and checks
that reducing `p_align` to the old input maximum fails the audit.
The file range ends with the last initializer, the memory range ends
with the last contribution, and no two TLS contributions overlap.
The whole initializer maps to the indicated bytes through PT_LOAD.
A zero-only block has no file bytes to check. Ordinary data can occupy
the same virtual range as `.tbss`, which lives in the per-thread copy.

The named audit rebases STT_TLS offsets and checks symbol sizes,
binding, visibility and the section's storage type and bounds. The
stripped audit starts at the entry point, follows TP-relative fields
and can follow a relocated pointer inside an initializer back to
ordinary data. With `-T`, both modes also replay the script. This can
locate storage retained only by `KEEP` after stripping. The tests use
a shared writable load, a separate 8 KiB-aligned template load, generated
words and a sparse zero-only template. Every placement still has to
satisfy the byte checks.
As for ordinary code, unreachable anonymous storage can prevent recovery.

[The declared header replay](../verification/link_reference_declared_runtime.py)
moves a zero-only template from `0x431020` to `0x430020`. The start
and the rounded end move by the same page, preserving the offset
from the thread pointer. Both programs exit 42. The named and stripped audits accept the
earlier image under its own script and reject it under the original
script. Repair must reproduce the original link byte for byte.

LLD 22.1.8 placed a lone `.tbss` at that earlier address even when
given the original script. The replay checks such an image against
both scripts, then sets the location counter explicitly and checks
the requested placement. LLD 23.1.1 used the requested address directly.

Given a selected site and its TLS winner, the [proofs](../verification/LinkReferenceTlsAuditProofs.lean)
relate the mapped field to the candidate TP. For a literal or zero-filled
byte, `Tls.Audit.delivered` reads the original value at the resulting
address in any valid collection of initialized thread blocks. Two images
can use different orders and different TPOFFs while delivering that value.

```sh
ld.bfd -static --eh-frame-hdr -o app start.o access.o vars.o
"$LEAN_PATH/LinkReferenceMain" --audit app --eh-frame-hdr start.o access.o vars.o
"$LEAN_PATH/LinkReferenceMain" --audit-stripped app --eh-frame-hdr start.o access.o vars.o
```

## Reproduction

Use the toolchain and build commands in [link-reference](link-reference.md).
Run from the repository root. The replay uses GNU ld, LLD when available
and optionally Bald. It audits full and sectionless images, including
reordered initializers, then checks mutations against the corresponding
contracts.

```sh
python3 verification/link_reference_tls.py "$LEAN_PATH/LinkReferenceMain" --bald target/debug/bald-elf
```

The [replay](../verification/link_reference_tls.py) supplies its own
freestanding startup. It reads AT_PHDR and AT_PHNUM from the Linux
auxiliary vector, copies the template into two fresh zeroed blocks and
switches FS using arch_prctl. Calling the same function on the first,
second and first block checks isolation and persistence. A bare static
kernel entry still has to install its own thread pointer.

The matrix covers separate definitions, archive extraction, local
symbols, zero-only and initialized-only blocks, page alignment and GC.
It checks TLS symbol values, both offset widths and signed addends.
An 8 KiB alignment on either the initializer or the zero tail exercises
the template's position within an alignment unit. The installer preserves
`p_vaddr % p_align` even when another linker makes it nonzero. A separate
8 MiB-aligned NOBITS case checks the offset and bounds the file size.
Negative controls change the emitted header, template, symbol and
relocation bytes, and exercise invalid input types, offsets and overflow.

## Dynamic providers

[The shared-object front end](link-dynamic.md) also accepts an
unversioned leaf library exporting strong default-visible TLS definitions.
Pass one or more regular objects. The linker packs the `.tdata` and
`.tbss` families separately, including suffixed sections from
`-fdata-sections`. Each family is optional. Individual alignments can
reach one page. This leaf profile rejects dependencies, ordinary data,
code, groups and relocations. Supplying a direct TLS dependency selects
the [consumer path](#dynamic-consumers). A regular object can still
supply its own TLS definitions there. The [provider test](../verification/link_dynamic_tls.py)
checks that glibc allocates distinct storage for equal names in both
modules, including the aligned zero tail of the local template.
The same dynamic symbol, string and hash writers
publish module-relative values. The zero tail consumes no file bytes,
so `.dynamic` can start at the same address as `.tbss`.

[The certificate](../verification/LinkReferenceDynamicTls.lean) uses
[the TLS provider reader](../verification/DynTlsElf.lean) on the finished
bytes. It supplies a witness module ID of one and a block size rounded to
the requested alignment. The actual loader selects its own module ID
and placement. [The proofs](../verification/LinkReferenceDynamicTlsProofs.lean)
connect the decoded symbols to the export rows and the decoded template
to every initialized and zero-filled byte. The [packing proofs](../verification/LinkReferenceDynamicTlsPackProofs.lean)
trace each byte and symbol back to its file and input section, including
the padding before an aligned contribution.

[`LinkReferenceCompare`](system-link.md#comparing-other-linkers) checks such a DSO
from another linker, with or without section headers.

```sh
(cd verification && python3 ../scripts/compile-lean.py --deps --exe LinkReferenceDynamicMain LinkReferenceCompare LinkReferenceDynamicProofs)
echo '__thread int x = 42;' | gcc -O2 -fPIC -x c -c -o vars.o -
ld.bfd -shared -soname vars.so -o other.so vars.o
"$LEAN_PATH/LinkReferenceCompare" other.so -shared -soname vars.so vars.o
python3 verification/link_dynamic_tls.py "$LEAN_PATH/LinkReferenceDynamicMain" --bald target/debug/bald-elf
```

[The replay](../verification/link_dynamic_tls.py) starts two workers
before dlopen and checks distinct, simultaneously live addresses in
all three threads. In the mixed case a GCC-built shared object reads
both values through global-dynamic TLS. The Lean linker constructs the
provider. The consumer and glibc's loader are external test inputs. The
multi-object replay combines seven definitions from three GCC and
Clang objects in both orders. It checks every initializer and zero
tail, alignment gaps, symbol offsets, GNU and System V hash lookup
and independent updates in three threads.

## Dynamic consumers

When a shared input imports STT_TLS, the [consumer builder](../verification/LinkReferenceDynamicTlsBatch.lean)
takes one or more PIC objects and direct TLS libraries in command
order. Supply unversioned, strong, default-visible TLS imports. Ordinary
data, calls between objects, callbacks and [zR unwind records](link-unwind.md#dynamic-images)
use the same packing and symbol resolution as other DSOs. The library
can combine imports with [public definitions](#public-tls-in-a-shared-library)
and [private TLS](#local-dynamic-access). The
builder preserves the input access models.

```sh
export LEAN_PATH=$(mktemp -d)
(cd verification && python3 ../scripts/compile-lean.py --deps --exe LinkReferenceDynamicMain LinkReferenceDynamicTlsConsumerProofs)
ref="$LEAN_PATH/LinkReferenceDynamicMain"
echo '__thread int x = 42;' | gcc -O2 -fPIC -x c -c -o vars.o -
echo 'extern __thread int x; int read_x(void) { return x; }' | gcc -O2 -fPIC -x c -c -o read.o -
"$ref" -o vars.so -shared -soname vars.so vars.o
"$ref" -o read.so -shared -soname read.so read.o vars.so
"$ref" --check read.so -shared -soname read.so read.o vars.so
LD_LIBRARY_PATH=. python3 -c 'import ctypes; print(ctypes.CDLL("./read.so").read_x())'
python3 verification/link_dynamic_tls_use.py "$ref" --bald target/debug/bald-elf
python3 verification/link_dynamic_tls_objects.py "$ref" --bald target/debug/bald-elf
```

The [instruction decoder](../verification/LinkReferenceDynamicTlsUse.lean)
checks each opcode, symbol, addend and paired call before allocating a
GOT entry per distinct name and access model. Ordinary slots come
first. All sections sharing a TLS request use one displacement target.
[The certificate](../verification/LinkReferenceDynamicTlsConsumer.lean)
checks the preserved instruction bytes, the combined GOT and the full
dynamic relocation list. This includes the descriptor's second word
and the zero-width call marker's two-byte instruction.

| Model | Input | Runtime words |
| --- | --- | --- |
| Global-dynamic | TLSGD followed by PLT32, GOTPCREL or GOTPCRELX | DTPMOD64 and DTPOFF64 |
| Initial-exec | GOTTPOFF | TPOFF64 |
| Descriptor | GOTPC32_TLSDESC followed immediately by TLSDESC_CALL | TLSDESC pair |

GD calls use `__tls_get_addr@GLIBC_2.3` in the x86-64 glibc
interpreter. Direct calls share one PLT entry. The `-fno-plt`
instruction instead reads a shared GLOB_DAT word before the TLS
tuples. A file can use both call conventions with the same resolver
symbol and the same TLS tuple. The exact paired relocation kind must
match the opcode and prefixes in the 16-byte sequence. IE requests
set DF_STATIC_TLS and require
available static TLS space. The loader resolves the descriptors from
.rela.dyn. The output contains no predetermined module IDs or TP offsets.

The [proofs](../verification/LinkReferenceDynamicTlsConsumerProofs.lean)
cover input pairing, sharing, disjoint slot extents and RIP-relative
addressing at any load bias. The mixed ELF reader decodes the dynamic
symbols and writable relocation sites. For each instruction, `access`
connects its slot to those rows and a successful provider lookup.
`providerAddress` uses the existing DTV and static descriptor model
under a valid thread-block placement. [The static TLS replay](dyn-tls.md#native-replay)
checks the installed GOT words and live addresses against glibc.
Actual loader allocation and
the glibc resolver implementation remain external.

The [replay](../verification/link_dynamic_tls_use.py) compares GNU ld,
Lean and optionally Bald with GCC-generated code and a mixed assembly
object. It checks both dependency orders, repeated and mixed uses,
late loading into a multithreaded process, distinct addresses and
writes, and rejection of damaged input sequences and output records.
The Lean consumer also runs against GNU ld and Bald providers.
[Indirect call tests](../verification/link_dynamic_tls_indirect.py)
cover GCC and Clang, with and without assembler relaxation, direct
and indirect calls in separate files, and malformed opcodes, addends,
offsets and symbol indices. The glibc PIE replay also checks both
resolver conventions during startup and on a worker thread.
[The multi-object replay](../verification/link_dynamic_tls_objects.py)
adds GCC and Clang function sections in both input orders, a constructor,
regular GOT and PLT entries and both binding modes. It rejects a local
patch over the descriptor call and a GD operand redirected to a descriptor
for the same symbol.

The [dynamic thread vector replay](dyn-dtv.md#lean-linked-instruction-fields)
forces dynamic descriptor allocation for Lean-linked libraries and
checks GD and TLSDESC access across three successive uses of one module
ID. Four persistent threads verify fresh initialization and cached writes.

## Comparing dynamic TLS

Give [`LinkReferenceCompare`](system-link.md#comparing-other-linkers) the file from
another linker and that linker's arguments. For example, use `read.o` and `vars.so` from
the previous example. The loader's library defines the version of `__tls_get_addr`.

```sh
target/debug/bald-elf -o other.so -z now -shared -soname read.so read.o vars.so /lib64/ld-linux-x86-64.so.2
"$LEAN_PATH/LinkReferenceCompare" other.so -z now -shared -soname read.so read.o vars.so /lib64/ld-linux-x86-64.so.2
python3 verification/link_dynamic_tls_compare.py "$ref" --bald target/debug/bald-elf
```

The proofs about [incremental links](link-dynamic-history.md) use an older comparison. Its
[decoder](../verification/LinkReferenceDynamicTlsCompareCode.lean)
uses each sized exported function to locate its own instructions. It checks
all bytes outside the input TLS sequences, then follows the actual
RIP-relative operands to the dynamic requests. Different function orders,
padding, symbol numbers, GOT offsets and relocation orders are allowed.
The decoder recognizes GD rewritten to a thread-pointer load and IE add,
and TLSDESC rewritten to an IE load and a two-byte NOP. It also accepts
descriptors in either DT_RELA or DT_JMPREL, and direct calls to a short
`.plt.got` stub or an ordinary PLT entry.

[The dedicated check](../verification/LinkReferenceDynamicTlsCompare.lean)
applies to eagerly bound callers whose only ordinary slots bind the
versioned resolver. It requires the same SONAME and ordered dependencies
and allows only unversioned TLS imports alongside that resolver.
By default both images use the same direct TLS providers. The
[equivalence theorem](../verification/LinkReferenceDynamicTlsCompareProofs.lean)
gives each input access the same provider byte in every valid thread
layout shared by the two runs. It reads the installed words in each
image and allows different load biases, resolver addresses and call
histories. It proves isolation and the initial value at the selected
address. The glibc services themselves and execution of surrounding
instructions are external.

The [replay](../verification/link_dynamic_tls_compare.py) runs all three linkers'
outputs in three threads. `LinkReferenceCompare` must reject a changed provider
order, damaged code, wrong symbol bindings, version changes and overlapping writes.

### Comparing shared libraries with code and TLS

The audit of [clients of an incremental library](link-dynamic-history.md) compares each
library with its fresh link. This is not a command. `LinkReferenceCompare` covers
C callers and [C++ and Rust libraries](link-unwind.md#exceptions-in-shared-libraries)
from other linkers.

[The shared reader](../verification/LinkReferenceDynamicRuntimeSharedSites.lean)
checks named GD, IE and descriptor operands and the versioned resolver.
An IE rewrite in a DSO requires DF_STATIC_TLS. The checked caller
contains the entire access, including the bytes that replace the call.
The reader also follows private GD and local-dynamic accesses to module-only
tuples. The [named access proof](../verification/LinkReferenceDynamicRuntimeSharedProofs.lean)
covers the selected definition's size, offset, module and initial bytes,
including an earlier definition in the search order. The
[private access proofs](../verification/LinkReferenceDynamicRuntimePrivateProofs.lean)
follow the loaded tuple and, for LD, the separate DTPOFF32 to the
owner's block. Both use the actual module numbers and static placements
of their own runs. The [static access proofs](../verification/LinkReferenceDynamicRuntimeStaticProofs.lean)
follow symbol-zero TPOFF64 and TLSDESC requests, including the separate
DTPOFF32 operands after a module-base descriptor. If GNU ld replaces a
private descriptor call with an IE load and a NOP, the comparison
checks the entire rewrite and the offset in its new slot. A private
GD call can also become a load from %fs:0 and an addition from that
slot. In that case the displacement occupies the old call operand.
The original and optimized paths both reach the owner's block.
Ordinary relocations and the descriptor service come from the loader. Each compared image must preserve the local
template layout and the selected TLS definitions.

### Assembly functions without `.size`

For handwritten assembly without a function size, the
[input reader](../verification/LinkReferenceDynamicRuntimeLabels.lean)
keeps the ELF size at zero. It bounds the instruction comparison by
the next function or object in the same input section, or by the end
of that contribution. A TLS instruction crossing this boundary fails.
A [unique definition](../verification/LinkReferenceDynamicRuntimeLabelProofs.lean)
must span the same interval in the other image without crossing another
declaration. For exported DSO functions the dynamic entry must agree
with the selected address, size, binding and version even if a static
symbol survives. The eager check still requires disjoint requests and
versioned resolver slots for these callers.

The [assembly replay](../verification/link_dynamic_tls_use.py) exercises
a zero-sized GD, IE and TLSDESC caller with and without section headers.
It changes the final instruction, redirects a public address and adds a
function boundary inside a TLS sequence. The [local-dynamic replay](../verification/link_dynamic_tls_local.py)
compares a negative DTPOFF32 addend with and without a frame. The
[selection replay](../verification/link_dynamic_tls_needed.py) checks
PIEs and DSOs under both GNU and LLD as-needed policies. Its PIE exits
with 42 or 31 according to the selected provider.

### GNU descriptor trampoline

With lazy binding, GNU ld can put TLSDESC records in DT_JMPREL and
advertise one extra PLT entry through DT_TLSDESC_PLT and DT_TLSDESC_GOT.
The [reader](../verification/LinkReferenceDynamicTlsStub.lean) checks the
pair when admitting a dependency and when comparing the library itself.
It checks both displacements, the executable mapping and the reserved
writable GOT words. These words must start with their ABI values and
stay clear of relocations, including the second word of a TLS descriptor.
The generated PLT frame must cover the extra entry after any ordinary
jump slots, even when their count is zero.

The [instruction proof](../verification/LinkReferenceDynamicRuntimeStubProofs.lean)
shows that invoking the loaded trampoline at any bias preserves RAX,
pushes the loader's link-map word and jumps through the advertised slot.
The loader supplies those word values and may resolve descriptors
without running the trampoline. The [client replay](../verification/link_dynamic_tls_library.py)
loads a sectionless GNU or Bald library from a Lean PIE and checks
rejection of damaged tags, instructions, GOT words and a shortened FDE.

### GNU properties and protected TLS calls

TLS libraries, ordinary helper DSOs and glibc PIEs accept the
[GNU ELF64 descriptors](link-reference.md#gnu-x86-properties). The
[merge](../verification/LinkReferenceDynamicProperties.lean) uses
all selected files before section GC. FEATURE_1_AND intersects
the bits for indirect branch tracking (IBT) and shadow stacks.
NEEDED words accumulate by union. USED words also require a
descriptor in every file. The generated glibc entry stub counts
as unmarked code. A protected main alone cannot enable IBT or
shadow stacks in that PIE.

The [comparison](../verification/link_dynamic_tls_properties.py)
adds an unmarked object to each PIE linked by GNU ld or Bald to
model the generated stub. On Ubuntu 24.04 all five startup
objects can carry IBT. The shared libraries still use their
original inputs so both forms of the PLT are exercised.

The linker keeps the largest 64-bit stack request, including an
explicit request for zero. A single selected file can contribute the
payload-free NO_COPY_ON_PROTECTED descriptor. The
[proofs](../verification/LinkReferenceDynamicPropertyProofs.lean)
show that these properties survive the glibc entry object's baseline
ISA adjustment. The generated entry also clears USED descriptors
in both legacy ISA encodings.

A nonempty result occupies one read-only, eight-byte-aligned note.
[Readback](../verification/LinkReferenceDynamicProtection.lean)
checks the mapping, the PT_NOTE and PT_GNU_PROPERTY extents and
the SHT_NOTE row. With IBT enabled the [PLT writer](../verification/LinkReferenceDynamicPlt.lean)
places a separate ENDBR64 jump in `.plt.sec` for each bound entry.
The corresponding JUMP_SLOT initially points to the ENDBR64
and push in `.plt`. The [proofs](../verification/LinkReferenceDynamicPropertyProofs.lean)
relate the merged bit to the selected inputs, show that collection
preserves it and follow a TLS resolver call through the emitted
bytes at arbitrary load bias.

The [replay](../verification/link_dynamic_tls_properties.py) links
GCC and Clang objects with branch, return and full protection.
It checks the properties against GNU ld, including the upper half
of a stack request and the difference between collected code and
an unextracted member of a regular or [thin archive](link-unwind.md#indexed-rust-libraries).
It exercises GD, IE and TLSDESC
libraries with GNU ld and Bald and retries a
throwing C++ thread-local initializer on a worker thread. The
programs run with lazy, immediate and repeated binding. The tests
check the ELF contract and execution, without assuming hardware
enforcement of CET.

For independent links, [the property check](../verification/LinkReferenceDynamicIbt.lean)
reads the program headers directly, including in a sectionless
library. It allows a glibc entry object to add the baseline x86-64
ISA requirement. Each replacement dependency in `--against` must
keep its own property words. With IBT enabled, the checker follows
each cold JUMP_SLOT to its ENDBR64 and verifies the relocation index,
jump back to PLT0 and reserved GOT words. The [loaded-code proofs](../verification/LinkReferenceDynamicRuntimeIbtProofs.lean)
establish the branch destinations after relocation and account for
the [two kinds of PLT frame](link-unwind.md#split-plt-frames).
The [mixed TLS replay](../verification/link_dynamic_tls_compare.py)
also compares callers using a combination of GD, IE, TLSDESC and
GOT-indirect resolver calls with and without CET.

An ordinary helper can also call another library through a protected
PLT. [The ordinary checker](../verification/LinkReferenceDynamicCompare.lean)
follows the call through the bound entry to its slot, then decodes
the slot's initial cold path. The [mixed test](../verification/link_dynamic_tls_properties.py)
links a PIE against a TLS definition and a two-library call chain.
It checks the helpers independently, including their property notes
and unwind rows after removing section headers.

## Public TLS in a shared library

A shared library can export strong, default-visible, unversioned TLS
alongside ordinary functions. Code in the defining object or another
object can take the address through GD, IE or TLSDESC. The linker
emits a named relocation even for an access in the defining object.
The loader may choose an earlier definition.

```sh
(cd verification && python3 ../scripts/compile-lean.py --deps --exe LinkReferenceDynamicMain --exe DynTlsLocalReplay LinkReferenceDynamicTlsPublicProofs)
ref="$LEAN_PATH/LinkReferenceDynamicMain"
echo '__thread int answer = 42; int *address(void) { return &answer; }' |
  gcc -O2 -fPIC -x c -c -o own.o -
"$ref" -o own.so -shared -soname own.so own.o
"$ref" --check own.so -shared -soname own.so own.o
python3 verification/link_dynamic_tls_public.py "$ref" --bald target/debug/bald-elf
```

[The checker](../verification/LinkReferenceDynamicTlsPublic.lean)
reads the output PT_TLS, alignment, symbol indices, sizes and versions.
It requires every public definition to fit the template. The
[lookup proofs](../verification/LinkReferenceDynamicTlsPublicProofs.lean)
show that a matching preload wins with a distinct module ID. Otherwise
the DSO's own definition wins before any direct dependency. Private
TLSLD still uses the defining module's ID in both cases.

[The test](../verification/link_dynamic_tls_public.py) compares Lean,
GNU ld and Bald with GCC and Clang code. It puts the same name in the
consumer and its dependency and optionally preloads a third definition.
Four threads compare the addresses returned by code in both libraries,
perform writes and check the unchanged values of the other definitions. Lean replays all three named models together
with TLSLD, and rejects a missing preload in the recorded scope and
conflicting module IDs.

## Importing TLS and functions together

A second shared library or a [glibc PIE](#tls-imports-at-process-startup)
can import a library's TLS and call functions from the same library.
The direct providers can mix [TLS-only libraries](#dynamic-providers)
and libraries with ordinary data or functions alongside public or private TLS.
The latter profile uses sized default-visible definitions without
symbol versions. A provider can access its own exports through GD,
IE or TLSDESC and use a private module tuple. Its ordinary imports
must resolve in the application scope or match the supplied system
ABI, including the versioned GD resolver in the interpreter. A TLS
provider can therefore call a versioned function in a separate
ordinary DSO passed via `--runtime`.

A provider's private TPOFF64 or TLSDESC request has symbol index zero.
[The reader](../verification/LinkReferenceDynamicTlsLibrary.lean)
bounds its addend by the owner's PT_TLS and requires DF_STATIC_TLS
for initial-exec. The [proof](../verification/LinkReferenceDynamicTlsLibraryProofs.lean)
covers both relocation tables and the full descriptor width. The
[replay](../verification/link_dynamic_tls_static.py) uses stripped GNU ld
and Bald libraries in a threaded PIE and checks invalid addends, flags,
and overlapping writes.

For `--against`, [the comparison](../verification/LinkReferenceDynamicRuntimeLibraryTls.lean)
matches each private tuple, offset or descriptor in both directions.
It checks the SONAME, alignment, storage extent, file bytes and
zero-filled suffix. It also compares the positions and destinations
of recognizable accesses in sized function exports to catch a swap
of two valid offsets. An IE slot may serve several callers after GD
or descriptor relaxation. A change of relocation kind requires a
matching decoded sequence in both files. When only a private startup
routine uses GD or TLSDESC, the checker pairs its access by dynamic
tag, execution order, function size and instruction position. This
works for both the arrays and the local calls in `.init` and `.fini`.
The versioned resolver entry can survive even if all GD calls were
relaxed away.

This additional check does not decode arbitrary
provider code. For a comparison against the original objects, use
[the shared reader](#comparing-shared-libraries-with-code-and-tls).
The [proofs](../verification/LinkReferenceDynamicRuntimeLibraryTlsProofs.lean)
give the same initial byte at the target of each matched record.

A provider linked with the GNU startup objects can have its own
initialization and finalization routines. [The reader](../verification/LinkReferenceDynamicTlsCrt.lean)
requires executable, file-backed targets for DT_INIT, DT_FINI and
the entries of both arrays. The arrays must be disjoint, have matching
size tags and use relative relocations (including RELR) or a function
symbol with a zero addend. Preinit belongs to the executable. The [proofs](../verification/LinkReferenceDynamicTlsCrtProofs.lean)
follow the records in the actual dependency order, recover each
installed callback address at the assigned load bias and show that
it survives other compatible writes and lazy calls. This checks the
loader's destination. The effects of running the callbacks are external.

A public constructor or finalizer can resolve to an earlier library.
For a symbolic entry, the [scope check](../verification/LinkReferenceDynamicTlsScope.lean)
follows the hash and version lookup and requires a function at an
executable address in the winning object. With `--against`, [both
scopes](../verification/LinkReferenceDynamicRuntimeInitializers.lean)
must choose the same names, versions and owners in callback order.
The [proof](../verification/LinkReferenceDynamicRuntimeInitializerProofs.lean)
pairs each symbolic lookup by its position, proves that the winner
has executable code and follows its relocation cell through eager
or lazy binding. This includes calls through the PLT inside the
direct startup routines.

For a [replacement application library](../verification/LinkReferenceDynamicRuntimeRoutines.lean),
the checker also pairs relative and symbolic entries in one sequence.
It orders them by destination, reversing the finalizers. The two
libraries may differ in their use of [GNU startup objects](#comparing-startup-callbacks).
The checker recognizes the added code and hooks before removing those
entries. A private callback needs a unique function name and size on
both sides or, when a symbol is absent, a unique indexed body with
matching instructions. The [instruction decoder](../verification/LinkReferenceDynamicRuntimeRoutineAccess.lean)
starts at the entry, follows ENDBR64, stack and frame setup and a
bounded set of register operations. It stops at an unknown instruction.
GCC can split a conditional trap into a cold function. A JE or JNE
displacement can move if the condition stays the same and both
targets contain UD2 in executable memory free of relocation writes.
A stripped body keeps every other byte outside checked requests,
including the arithmetic between two calls and any remaining suffix.
[The startup replay](../verification/link_libc_routines.py) replaces
a library with private TLS and changes the guard, its destination
and the trap bytes independently.

An initial-exec, general-dynamic or TLSDESC access can move when the
relocations identify the same named definition and size or the same
private offset inside the library's TLS template. A local-dynamic
access needs a module lookup with a zero second word. Its subsequent
DTPOFF32 operands stay in the body. For either dynamic lookup the
checker follows the direct or GOT-indirect call to the versioned
`__tls_get_addr`. An ordinary object load needs a GLOB_DAT slot
for the same named definition with matching type and size.
The [proofs](../verification/LinkReferenceDynamicRuntimeRoutineProofs.lean)
pair each provider and callback and account for each byte in the
indexed comparison. For each private slot, `loadedPair` follows the
matching targets through the two relocation batches to the installed
words at their own load biases.

[The callback replay](../verification/link_dynamic_tls_callbacks.py)
exchanges the order of two direct libraries and checks both outcomes.
It also imports versioned callbacks through `--runtime`. Moving
relocation records while preserving their destinations still passes
`LinkReferenceCompare`. Exchanging the destinations changes the order of the callbacks and
fails the comparison. The same executable returns 42 with two private
constructors and 1 without them. The replay rejects the missing pair,
a reversal in either RELA or packed RELR and a load redirected to a
second TLS variable of the same size. A stripped provider can move a
GD tuple and its resolver call, or a TLSDESC pair. Retargeting a tuple
or changing the resolver call or descriptor register fails.

[Private storage tests](../verification/link_dynamic_tls_owner.py)
strip both libraries, use RELA and packed RELR, and run with lazy,
eager and repeated binding. Two constructors turn 1 into 7 and then 42.
Reversing them returns 12. Directing just the first store to another
valid TLS object returns 6. The checker rejects both substitutions
and also checks each separate resolver call in an unoptimized body.
The same replay exercises libraries in which only startup and teardown
code uses GD or TLSDESC. GNU ld shares each variable's initial-exec
word with an exported reader. Both directions of replacement pass.
Changing the rewritten address calculation or padding fails.

The weak startup hooks for profiling, TM clone registration and
finalization require a GLOB_DAT slot. Only `__cxa_finalize` can also
have a JUMP_SLOT. Its version is GLIBC_2.2.5 when the library needs
libc. A weak requirement for this version is allowed only if every
user is the weak finalizer. GNU ld and Bald can assign different
version indices to unversioned weak hooks.

Using `own.so` from the [example above](#public-tls-in-a-shared-library),

```sh
echo 'extern __thread int answer; extern int *address(void);
int main(void) { return address() == &answer ? answer : 1; }' |
  gcc -O2 -fPIE -x c -c -o client.o -
"$ref" -o client -rpath '$ORIGIN' -pie --dynamic-linker /lib64/ld-linux-x86-64.so.2 --glibc client.o --as-needed own.so
./client || test "$?" = 42
python3 verification/link_dynamic_tls_library.py "$ref" --bald target/debug/bald-elf
```

[The library reader](../verification/LinkReferenceDynamicTlsLibrary.lean)
uses the dynamic hashes, symbol table, versions, relocations and
program headers. It checks the GD pair even when other rows separate
the two entries, and accepts descriptors in DT_RELA or DT_JMPREL.
[The proofs](../verification/LinkReferenceDynamicTlsLibraryProofs.lean)
recover the physical value and size of each definition. Function
addresses must point to file-backed executable code. The entire extent
of each ordinary object must fit a load segment. Every byte of
a TLS object fits the template and starts with the corresponding
initializer or zero in a new thread. Loader writes leave all bytes
copied from the template intact. For a private module tuple the
second word is bounded by the module size and protected from all
other relocation writes. The [scope proofs](../verification/LinkReferenceDynamicTlsScopeProofs.lean)
cover ordinary requests from both the consumer and its dependencies.

[The replay](../verification/link_dynamic_tls_library.py) builds the
provider with Lean, GNU ld and Bald and links clients against each.
It checks both dependency orders, retention through a function alone,
a zero-only provider, callbacks, a pthread, and access from the main
thread. Negative cases change the helper version, symbol sizes,
permissions, slot destinations, addends and GD pairing. A second
case removes the section headers from a library with packed
callbacks. Two constructors change the initial thread's value from
1 to 42. A new pthread still sees 1. The destructor checks the
initial thread again at process exit.

### Ordinary dependencies alongside TLS

[The inventory](../verification/LinkReferenceDynamicTlsBatch.lean)
preserves the retained SONAMEs in order. Only a real PT_TLS contributes
a module number and static storage. Ordinary libraries can supply
versioned data and functions before or after a TLS provider. A caller
can also reach TLS just by calling an exported function. For indirect
ordinary dependencies supply any missing files after `--runtime`.
The mixed path requires direct TLS providers and ordinary dependencies
without indirect functions.

[The reader](../verification/LinkReferenceDynamicTlsScope.lean)
reopens the whole application scope. It follows DT_NEEDED, checks
symbol lookup in hash order, and lowers ordinary application requests.
A PC-relative import of data can require a COPY into the executable.
The source can be an ordinary library or the very same library that
supplies TLS. The copy occupies its full dynamic size. Ordinary
libraries can also supply copies to programs with only local TLS or
C++ exceptions. Startup still checks the TLS fields and exception metadata.
[The proofs](../verification/LinkReferenceDynamicTlsScopeProofs.lean)
connect the selected names and versions to the physical tables and
recover the copied bytes after compatible writes and PLT calls.

[The mixed replay](../verification/link_dynamic_tls_mixed.py) exercises
GCC and Clang clients with all three linkers. It changes the order of
competing providers and checks versioned symbols, 20-byte copies, a
missing runtime dependency and a function-only caller. Another client
retains a TLS provider solely for its array. The DSO and the executable
must agree on the address and updated value of its last element.

### Independent runtime dependencies

[The comparison](../verification/LinkReferenceDynamicRuntimeBindings.lean)
rebuilds the dependency graph for each image. The candidate can have its own
direct libraries, in dependency order, and its own runtime-only libraries.

[The provider replay](../verification/link_dynamic_provider_calls.py)
keeps the executable identical and changes the order of two calls in
a TLS or ordinary library. This changes the return code from 42 to
24, including when the replaced object is a runtime-only dependency.
The checker also rejects a redirected local call and a switch to a
different GOT slot. Equivalent stripped libraries with different text
and GOT placements pass.

[The replacement proof](../verification/LinkReferenceDynamicRuntimeReplacementProofs.lean)
identifies the exact files in the second graph. Their SONAMEs must
match, and runtime-only libraries cannot acquire direct TLS module
numbers. Both graphs must agree on the application dependency edges
and the loader's breadth-first order. The same name, type, version
and SONAME must win the ordinary lookup alongside the TLS requests.
For COPY the provider must also find the executable
definition on the reverse lookup. The source section and symbol offset
determine alignment. A source without section headers uses the
conservative alignment implied by its address up to one page.

[The binding proofs](../verification/LinkReferenceDynamicRuntimeBindingProofs.lean)
cover these searches and the initial contents of plain data objects.
Both providers must have the same size and contents, with no relocation
writing into the object. A file-backed zero can match a byte of BSS.
The function implementation and changes made by constructors remain
external. [The replay](../verification/link_dynamic_tls_scope.py)
substitutes libraries with the same SONAME and changes one property
at a time, including which library provides a function with an
unchanged return value.

For each dependency's own undefined ordinary imports, [the reader](../verification/LinkReferenceDynamicRuntimeLibrary.lean)
compares the requested version, weak binding, addend and winning
definition. A GOT slot can replace a lazy PLT entry. The
[proof](../verification/LinkReferenceDynamicRuntimeLibraryProofs.lean)
follows each hash search to the selected symbol or unresolved weak
reference and checks the actual loader write or lazy binding plan.
Four weak GNU startup hooks can be absent from one ordinary DSO.
They must be unresolved and match the checked initialization,
frame registration and finalization code. The replay replaces both
indirect providers of a relay and then removes the first definition.
The application still exits 42, but both comparisons reject the new
winner.

[The operand decoder](../verification/LinkReferenceDynamicRuntimeOperands.lean)
ties each ordinary data reference in a checked caller to the same
symbol index. For GOT operands it includes the register and any
trailing immediate. For direct COPY references it carries the signed
input addend to the new address. [The proofs](../verification/LinkReferenceDynamicRuntimeOperandProofs.lean)
follow both loaded operands and recover the winning GOT word or
the bytes copied from the relocated provider. The loader witnesses
use the selected application writes alongside TLS. ABI services and
unrelated relocations still have externally supplied values. The
replay redirects a single array access while leaving every dynamic
symbol and relocation intact.

## Local-dynamic access

Local-dynamic code can share a library with imported GD, IE and
descriptor accesses. Supply one or more PIC objects with local or
strong hidden STT_TLS definitions in `.tdata`, `.tbss` or their
subsections. A hidden definition and its users can be in separate
files. Ordinary GOT and PLT entries, callbacks, RELRO, packed relative
relocations and [zR unwind records](link-unwind.md#dynamic-images) use
the same linker as the other TLS consumers.

```sh
(cd verification && python3 ../scripts/compile-lean.py --deps --exe LinkReferenceDynamicMain --exe DynTlsLocalReplay)
ref="$LEAN_PATH/LinkReferenceDynamicMain"
echo 'static __thread int n = 41; int next(void) { return ++n; }' |
  gcc -O2 -fPIC -ftls-model=local-dynamic -x c -c -o local.o -
"$ref" -o local.so -shared -soname local.so local.o
"$ref" --check local.so -shared -soname local.so local.o
python3 -c 'import ctypes; print(ctypes.CDLL("./local.so").next())'
python3 verification/link_dynamic_tls_local.py "$ref" --bald target/debug/bald-elf
python3 verification/link_dynamic_tls_private.py "$ref" --bald target/debug/bald-elf
```

The [input reader](../verification/LinkReferenceDynamicTlsLocalInput.lean)
pairs each TLSLD or private TLSGD with a PLT32, GOTPCREL or GOTPCRELX call to
`__tls_get_addr@GLIBC_2.3`. Local-dynamic pairs share one GOT entry
after the named TLS slots with a symbol-zero DTPMOD64 and a zero
second word.
The helper returns the calling thread's module base. Each DTPOFF32
field adds a module-relative displacement, including any signed
addend that stays within the input contribution.

For a local or hidden global-dynamic target, the linker reserves one
tuple per distinct TLS position. The first word has the same symbol-zero
module relocation. The second word already holds the offset of that
variable, so the resolver returns its address directly. Interposable
global-dynamic targets continue to use named dynamic relocations.

The [checker](../verification/LinkReferenceDynamicTlsLocal.lean)
reopens the emitted library. The [proofs](../verification/LinkReferenceDynamicTlsLocalProofs.lean)
relate the RIP-relative fields to the module index and versioned PLT
or GOT entry at any load bias. The [runtime proof](../verification/LinkReferenceDynamicTlsLocalRuntime.lean)
uses a distinct module ID for the consumer. After any history of PLT
updates, the code reads that ID and the fixed second word. The selected
thread's address holds the input byte or a zero in the uninitialized
tail on installation. Other threads' writes preserve that byte.

The [replay](../verification/link_dynamic_tls_local.py) uses GCC, Clang
and a signed-addend assembly case. It loads three libraries with the
same private names into a process with two existing workers, checks
nine simultaneous addresses, and verifies that writes remain private
to each thread and library. It compares with GNU ld and optionally Bald.

The [mixed replay](../verification/link_dynamic_tls_private.py) preloads
a four-object DSO and a leaf provider. [Lean](../verification/DynTlsLocalReplay.lean)
rebuilds the plan from the original objects, reads the produced image,
checks both live resolver entries and all TLS words, and follows the
instruction fields to 36 addresses in four threads. GCC at `-O0` supplies
private GD calls through both PLT and GOT. One case mixes those calls
with a separate local-dynamic lookup in another file. The replay rejects
swapped private addresses, duplicate module IDs, a preemptible target
and an addend crossing an input boundary. Glibc supplies the module IDs,
thread placements and resolver addresses. The replay leaves unrelated
ordinary bindings abstract.

### Private initial-exec and GNU2 descriptors

For local and hidden definitions the [input reader](../verification/LinkReferenceDynamicTlsStaticInput.lean)
checks GOTTPOFF or a paired GOTPC32_TLSDESC and TLSDESC_CALL. The
[linker](../verification/LinkReferenceDynamicTlsBatch.lean) reserves
one word per initial-exec target and two words per descriptor. A
symbol-zero relocation supplies the offset in the owner's template.
A descriptor for `_TLS_MODULE_BASE_` has offset zero. The separate
DTPOFF32 operands select variables within that block.

The [checker](../verification/LinkReferenceDynamicTlsStatic.lean)
follows each RIP-relative displacement to its assigned slot and
checks the file byte or zero-filled position. The [proofs](../verification/LinkReferenceDynamicTlsStaticProofs.lean)
follow the installed words after a compatible call history. The
module ID selects the owner's thread block even when the search
order contains earlier definitions. The descriptor proof uses
glibc's static TLS resolver convention.

The [replay](../verification/link_dynamic_tls_static.py) checks
the live descriptor and initial-exec words in a DSO using all
four models. Four threads read and update hidden data while a
preloaded module exports the same names. Another library has only
private zero-filled storage after section GC.

```sh
python3 verification/link_dynamic_tls_static.py "$ref" --bald target/debug/bald-elf
```

## Glibc startup

On Linux x86-64 with glibc 2.34 or later, `--glibc` links a PIE
defining `main`. [Ordinary C startup](link-dynamic.md#calling-the-library-from-c)
supports TLS in one or more regular objects. The linker supplies the entry point and
a dependency on `libc.so.6`. The C and C++ paths need no CRT object or
host library at link time. [Rust panic handling](link-unwind.md#rust-panics-in-a-pie)
takes a shared Rust standard library from the same toolchain as the
object. The interpreter receives control from the kernel, assigns FS
and initializes TLS for the main thread and for pthreads.

```sh
export LEAN_PATH=$(mktemp -d)
(cd verification && python3 ../scripts/compile-lean.py --deps --exe LinkReferenceDynamicMain LinkReferenceCompare LinkReferenceDynamicLibcTlsProofs)
ref="$LEAN_PATH/LinkReferenceDynamicMain"
echo 'static __thread volatile int x=40; int main(int argc, char **argv) { return x+argc; }' |
    gcc -O2 -fPIE -x c -c -o main.o -
"$ref" -o app -pie --dynamic-linker /lib64/ld-linux-x86-64.so.2 --glibc main.o
"$ref" --check app -pie --dynamic-linker /lib64/ld-linux-x86-64.so.2 --glibc main.o
./app argument || test "$?" = 42
gcc -pie -o other main.o
python3 verification/link_libc.py "$ref" --bald target/debug/bald-elf
```

[Input packing](../verification/LinkReferenceDynamicLibcInput.lean)
groups code, read-only data, initialized writable data, `.tdata`
and `.tbss` by family, preserving each contribution's alignment up
to one page. The startup stub saves the interpreter's finalizer,
passes argc, argv, the stack end and null init/fini, computes the
address of main and calls `__libc_start_main@GLIBC_2.34` through
the PLT. A return from main goes through libc's normal exit path.

[`LinkReferenceCompare`](system-link.md#comparing-other-linkers) follows the entry
point of another linker's file through the startup objects to `main`.

The older audit of a stub without startup objects reads
[the entry sequence](../verification/LinkReferenceDynamicRuntimeEntry.lean).
It follows either a GOT call or the jump at the start of a PLT stub.
The [proofs](../verification/LinkReferenceDynamicRuntimeEntryProofs.lean)
give the relocated addresses of `main` and the binding slot for any
load bias and any history with the recorded destinations and widths.

### Split startup calls

A glibc PIE or shared library can supply x86-64 `.init` and `.fini`
[call fragments](../verification/LinkReferenceDynamicRoutines.lean)
without the system startup objects. Each nonempty contribution must
consist of complete five-byte near calls with one PC32 or PLT32 RELA
field apiece. The linker checks local function entries, including
section-symbol addends, and requires function definitions or strong
imports. It preserves input order within each routine and keeps both
the fragments and their callees during section collection.

Each present routine gets its own DT_INIT or DT_FINI entry into
executable text. The generated wrapper starts with ENDBR64, aligns
the stack once, fills alignment gaps with NOPs and returns after the
last call. An absent routine has no tag. The
[packing proofs](../verification/LinkReferenceDynamicRoutineProofs.lean)
cover the original call bytes and the surrounding wrapper. The
[loader theorem](../verification/LinkReferenceDynamicArrayProofs.lean)
places DT_INIT between preinit and the initializer array, and DT_FINI
after the reversed finalizer array.

[The replay](../verification/link_libc_routines.py) runs GCC and
Clang handlers linked by Lean, GNU ld and Bald. It checks TLS state
through teardown, both binding modes, interposition, a lone routine,
RELR and malformed calls. Arbitrary startup instructions and explicit
`crti.o` and `crtn.o` inputs remain outside this reader.

### Comparing startup callbacks

The [callback comparison](../verification/LinkReferenceDynamicRuntimeCallbacks.lean)
is part of the older audit of a glibc PIE or shared library.
It reads DT_PREINIT_ARRAY, DT_INIT_ARRAY and DT_FINI_ARRAY with their
sizes, requires disjoint tables and follows their actual relocation
records. Each application entry must select the original local function,
the same imported function or the same interposable definition.
For local code, the checker identifies the function independently of
the callback pointer. A stripped image with ambiguous definitions
fails the check.

GNU startup objects can add DT_INIT, DT_FINI and one entry each to
the init and fini arrays. [The decoder](../verification/LinkReferenceDynamicRuntimeCrt.lean)
recognizes the x86-64 routines by their instructions, branches and
hook slots. It checks the completion flag, finalizer and private handle
and supports an empty transaction clone table. [Split calls](#split-startup-calls)
can follow the optional profiling hook. The
[direct routine comparison](../verification/LinkReferenceDynamicRuntimeStartupCalls.lean)
walks the machine code starting at each tag. It accounts for every
call and accepts only complete NOP instructions in alignment gaps.
The two images can have different padding, prefixes and PLT slots.
A missing, repeated or reordered call fails the check.

[The direct call proofs](../verification/LinkReferenceDynamicRuntimeStartupCallProofs.lean)
follow the corresponding rel32 transfer at any load bias. Local calls
reach the identified function entry. Imported and interposable calls
reach the checked dynamic request through the PLT. The
[wrapper proofs](../verification/LinkReferenceDynamicRuntimeFragmentProofs.lean)
cover stack adjustments, padding and the return under loader writes.
The replay includes a call into a TLS provider followed by a C++
throw, cleanup and catch before main. It also redirects the provider
call and corrupts the stack adjustment, padding and return.

[The proofs](../verification/LinkReferenceDynamicRuntimeCallbackProofs.lean)
account for every installed word, including the extra startup entry.
Under the loader's binding rules, both images visit application
initializers in the same priority order and finalizers in the same
reverse order. Callback effects are tested by execution.
[The replay](../verification/link_libc_callbacks.py) exercises all three
tables after GC, explicit and packed relocations, stripped executables
and interposition through `LD_PRELOAD`. It swaps pointers, duplicates
a startup routine and changes a table's size, address or code.

```sh
python3 verification/link_libc_callbacks.py "$ref" --bald target/debug/bald-elf --clang clang
```

### Glibc imports and runtime checks

The [versioned glibc imports](../verification/LinkReferenceDynamicLibcInput.lean)
include `pthread_create`, `pthread_join`,
`dlopen`, `dlclose`, `dlsym` and `dlerror` at GLIBC_2.34 and
`puts`, `printf`, `snprintf`, `vsnprintf`, `getenv`, `getpid`, `backtrace`,
`write`, `exit`, `_Exit`, `abort` and `__cxa_atexit` at GLIBC_2.2.5.
For calls to other libraries, see
[application dependencies](link-dynamic.md#calling-the-library-from-c).
The object can use local-exec TLS and PC-relative addressing in code. Simple GNU and LLVM
zR [unwind records](link-unwind.md#dynamic-images) are indexed automatically.
The [C++ exception profile](link-unwind.md#c-exceptions-in-a-pie)
adds weak hidden COMDAT pointers to the personality routine and
supported RTTI objects, their dynamic relocations and runtime imports.
C++ objects use the same multi-object packing as C and can include
ordinary BSS and global constructors. Rust objects use the same placement,
including TLS from separate crates. They support hidden function
definitions, indirect calls, function loads
and local pointers in `.data.rel.ro.*`. A
[mixed Rust and C++ program](link-unwind.md#unwinding-between-rust-and-c)
can run both languages' cleanups while unwinding on each pthread.
Use `-rpath DIRS` before `-pie` to supply a RUNPATH for these programs.

Every such program has one [image type](../verification/LinkReferenceDynamicTlsStartup.lean) and one
certificate, whether or not it uses TLS, exceptions or several objects.
The check decodes the executable's dynamic directory, hash tables,
version requirements and PLT requests. It also checks the actual
instruction fields and every planned ELF field.
[The proofs](../verification/LinkReferenceDynamicTlsStartupProofs.lean)
connect the physical entry point to the published main and the first
PLT slot at any load bias. They establish the slot's JUMP_SLOT record
and its cold and hot dispatch. Resolution to a particular system libc,
register setup and execution are outside the proof.

The [PIE TLS proofs](../verification/LinkReferenceDynamicLibcTlsProofs.lean)
connect the input sites to the final placement and recover PT_TLS
using the ELF header's program table offset, stride and count.
For a TPOFF32 or TPOFF64 that targets a byte inside the main TLS block,
`TlsStartup.localAddress` reads the physical field, extends it and adds the thread
pointer. With a valid variant-II placement the result is the address of
that thread's initialized or zero-filled byte. Filtering a sequence of
in-bounds writes down to the same thread and module leaves the observed
byte unchanged. The loader supplies the thread pointer and block list.

[The replay](../verification/link_libc.py) compares Lean, GNU ld and
optionally Bald using the same GCC objects. It checks argc, argv, envp,
getenv, exit status, buffered output and independent pthread TLS under
lazy, eager and repeated binding. A mixed-width assembly case checks
positive and negative addends and a 64-byte-aligned zero tail. A separate
example checks two caller PCs with backtrace. The replay damages the
startup code, both offset widths, template, headers and dynamic tables
and checks rejection.

### Stack guards and fortified calls

The x86-64 glibc stack guard lives at `%fs:0x28` in the thread control
block, separate from the application's TLS template. The compiler can
generate a call to `__stack_chk_fail` at GLIBC_2.4. The linker also
recognizes the GLIBC_2.3.4 checked forms of `memcpy`, `memmove`,
`memset`, `printf`, `vprintf`, `snprintf` and `vsnprintf`. A reference
to one of these checks can select the runtime path for a shared
library even without a C++ personality.

[The proofs](../verification/LinkReferenceDynamicGuardProofs.lean)
show that a matched caller retains each input guard load or subtraction
outside rewrite ranges, including after PLT calls. For a strong call,
both images reach a slot with the specified name, provider and version.
The interpreter supplies the thread control block and initializes
the guard value. The proofs leave the checks inside glibc to glibc.

[The replay](../verification/link_libc_guard.py) uses GCC and Clang
with `-fstack-protector-strong -D_FORTIFY_SOURCE=3 -fcf-protection=full`.
It checks memory and formatting operations on TLS, independent threads
using a guarded shared library, and a C++ cleanup on both return and
throw. The native shared links use `-nostartfiles` to preserve the
inputs' control-flow properties. Each expected GOT or PLT slot comes
from the compiler's actual call relocation. The comparison rejects
changes to the guard displacement and the symbol version.

## Rust threads and TLS destruction

The [Rust ABI reader](../verification/LinkReferenceDynamicRustStd.lean)
derives object imports from the same shared libstd used for functions.
An unversioned global STT_OBJECT needs a Rust name and a nonempty
extent inside a LOAD. This supports the shared minimum stack size
cached by generated thread-creation code. The PIE takes its address
from a GLOB_DAT slot shared by the caller's RIP-relative loads.

[`RustStd.object`](../verification/LinkReferenceDynamicRustStdProofs.lean) and [`TlsStartup.rustData`](../verification/LinkReferenceDynamicImportProofs.lean)
connect the object to its decoded library row, the undefined data
symbol in the PIE. `TlsStartup.pointer` gives the word at the GOT entry
after any sequence of lazy calls. Runtime interposition still depends on the
loader's resolution scope.

[The replay](../verification/link_libc_rust_thread.py) builds
[a Rust main](../verification/link_libc_rust_thread.rs) with the pinned
toolchain. It uses `thread::spawn` and `thread::scope`, with one ordinary
return and one unwinding worker in each pair. After both joins the
parent checks the typed panic payload and the count and final values
of the worker TLS destructors. It also checks its own fresh initializer.
GNU ld and Bald execute the same object under lazy and eager binding.
Mutations cover the load, the slot relocation, the dynamic type,
the initializer and invalid libstd object extents.

```sh
python3 verification/link_libc_rust_thread.py "$LEAN_PATH/LinkReferenceDynamicMain" --bald target/debug/bald-elf
```

## C++ TLS initialization and destruction

In a glibc PIE, a C++ function-local `thread_local` can use a guard and
a destructor. GCC and Clang register its destructor with
`__cxa_thread_atexit@CXXABI_1.3.7`. A global constructor can register
a process destructor with `__cxa_atexit@GLIBC_2.2.5`. Both registrations
need the same private `__dso_handle`, normally supplied by the CRT.

[The linker](../verification/LinkReferenceDynamicHandle.lean) reserves
one aligned word at the end of `.data.rel.ro` on demand and gives it
a hidden regular definition. No user object may define this reserved
symbol in the CRT-free profile. A relative relocation makes the word
point to itself. [The proofs](../verification/LinkReferenceDynamicHandleProofs.lean)
preserve preceding bytes and placements, exclude the handle from the
dynamic symbol table, follow direct arguments through lazy binding,
and show that a GOT load or comparison sees the same address as the
handle itself. The result covers RELA and RELR at any load bias.

```sh
python3 verification/link_libc_lifetime.py "$ref" --bald target/debug/bald-elf --clang clang
```

In the older audit the [registration check](../verification/LinkReferenceDynamicRuntimeRegistration.lean)
also handles a zero-sized private symbol from the system startup files.
After stripping, a unique self-relative relocation can identify the
word. [The loaded address proof](../verification/LinkReferenceDynamicRuntimeRegistrationProofs.lean)
covers direct arguments, GOT loads and comparisons, relaxed LEAs and
an explicit copy of the pointer in an input object. Each image can use
a different load bias.

The replay compares GNU ld, Bald and Lean. It redirects registration
arguments and changes individual pointer addends. The first construction
throws and the next access retries. Each of three joined workers
then destroys its two objects once in reverse order. The main thread
does the same before the global destructor runs. A separate executable
checks the single-object path without exception tables. The runtime
controls the guard, calls to destructors and their execution order.

### Retrying a shared local static

A function-local static shared by all threads can call
`__cxa_guard_acquire`, `__cxa_guard_abort` and `__cxa_guard_release`
at CXXABI_1.3. Abort lets another thread retry initialization.
Release makes the constructed object available to later callers.
GCC 14 can use `__cxa_call_terminate` at CXXABI_1.3.15 on the
exceptional exit of a nonthrowing destructor.
[The call proof](../verification/LinkReferenceDynamicGuardCalls.lean)
recovers each strong import's name, version and relocation by following
the instruction through a PLT entry or a GOT operand. Distinct names
require distinct slots after any two lazy call histories. This matters
for abort and release, which have the same signature and ABI version.

[The replay](../verification/link_libc_once.py) starts initialization
on a worker. The constructor throws. Its cleanup uses
`std::uncaught_exceptions` at GLIBCXX_3.4.22 to record depths one,
two and one in TLS while throwing and catching a second exception.
After joining the worker the main thread checks its own untouched
state and retries successfully. A second worker uses the initialized
object. The test checks for exactly one destructor call at process
exit and rejects exchanged guard slots and a changed version.
The actual guard protocol and the exception counter belong to libstdc++.

```sh
python3 verification/link_libc_once.py "$ref" --bald target/debug/bald-elf --clang clang
```

## TLS across translation units

A [multi-object C PIE](../verification/LinkReferenceDynamicLibcObjects.lean)
can define TLS in any regular object. The same packing pass places ordinary
and thread-local contributions. Initialized sections go into `.tdata`.
Zero-fill for `.tbss` extends PT_TLS independently of the ordinary BSS
at the end of PT_LOAD. The program can use callbacks, local addresses,
ordinary imports, global pointers and unwind tables at the same time.

```sh
echo '__thread int n = 41;' | gcc -O2 -fPIE -x c -c -o state.o -
echo 'extern __thread int n; int main(void) { return ++n; }' |
    gcc -O2 -fPIE -x c -c -o use.o -
"$ref" -o client -pie --dynamic-linker /lib64/ld-linux-x86-64.so.2 --glibc use.o state.o
./client || test "$?" = 42
python3 verification/link_libc_tls_objects.py "$ref" --bald target/debug/bald-elf
```

[The TLS reader](../verification/LinkReferenceDynamicExecTls.lean)
accepts TPOFF32 and TPOFF64 with signed addends and RIP-relative
GOTTPOFF loads or adds. Regular definitions in the main executable
bind locally. Each distinct initial-exec target gets one read-only
word in `.got.tpoff`, including when several input files request it.
The original opcodes and registers survive. The offsets need no
runtime relocation. This path requires the TLS definitions at link
time and does not export them to other modules.

[The proofs](../verification/LinkReferenceDynamicExecTlsProofs.lean)
cover slot sharing and the address computed by both instruction forms
at arbitrary load bias after any sequence of modeled PLT calls.
The certificate checks file mappings and excludes runtime writes
to these bytes. `Libc.executableByte` supplies the same per-thread
initialization and isolation result as for the single-object path.

[The replay](../verification/link_libc_tls_objects.py) combines two files
defining TLS with a third using the variables from startup callbacks,
main and a pthread. GCC and Clang generate initial-exec and local-exec
accesses. An assembly case checks both immediate widths, signed addends
and the exact displacement to the offset slot. GNU ld and Bald run the
same objects. Input and output mutations exercise both readers.

### Collecting TLS inputs

`--gc-sections` follows regular and dynamic TLS references from live
code. Unreferenced per-variable `.tdata.*` and `.tbss.*` contributions
disappear before layout, relaxation and computation of the thread
pointer. `SHF_GNU_RETAIN` and constructor arrays provide independent
roots. A dead imported access needs neither a TLS slot nor a resolver
call. See [runtime collection](link-unwind.md#collecting-a-glibc-pie-or-runtime-library)
for the library selection rules and the GCC and Clang replay.

### Relaxing PIC sequences in a glibc PIE

For a regular definition, [the linker](../verification/LinkReferenceDynamicTlsRelax.lean)
can also consume compiler-generated PIC code. It checks paired relocations,
instruction bytes, symbol identity and occupied ranges before replacing
the sequence in place.

| Input | Executable instruction sequence |
| --- | --- |
| TLSGD and a direct or GOT call to `__tls_get_addr` | Load the thread pointer from `%fs:0` and add the signed offset with LEA |
| TLSLD and a direct or GOT call | Load the thread pointer with padding to match the original length |
| DTPOFF32 in the same code section | Use the signed executable offset, including the input addend |
| GOTPC32_TLSDESC and TLSDESC_CALL | Load the signed immediate into RAX and pad with a two-byte NOP |

For the GNU2 local-dynamic sequence, the compiler names
`_TLS_MODULE_BASE_` in a descriptor pair. The linker checks the
undefined TLS declaration, writes a zero immediate for the module
base, and includes the thread-pointer adjustment in each DTPOFF32
field. The marker has no storage or dynamic symbol. An imported GD
access in the same section still calls the resolver.
[The proofs](../verification/LinkReferenceDynamicTlsRelaxProofs.lean)
establish equal instruction footprints and the resulting operand and
opcode bytes after runtime relocation and PLT calls. The address proofs
above apply to the new signed fields. The model assumes the glibc
thread pointer convention. It does not infer register use across
arbitrary instructions between TLSLD and DTPOFF32.

[The replay](../verification/link_libc_tls_relax.py) compares GNU ld, Bald
and Lean with GCC and Clang code on the initial thread and a pthread.
It checks every relaxed field and tests mixed regular and imported
references, including GOTPCREL and GOTPCRELX calls.

### Comparing TLS in independently linked PIEs

Compare another linker's program with
[`LinkReferenceCompare`](system-link.md#comparing-other-linkers) and the command that
made it. The [replay](../verification/link_libc_tls_compare.py) does this with and
without section headers, and changes the template, instruction bytes, symbol extent and
loader requests one at a time.

```sh
python3 verification/link_libc_tls_compare.py "$ref" --bald target/debug/bald-elf
```

The older audit is still used for [clients of an incremental library](link-dynamic-history.md).
[The comparison](../verification/LinkReferenceDynamicRuntimeLoad.lean)
starts with the entry checks. It compares the file-backed prefix,
zero-fill extent and alignment of PT_TLS. It locates each sized caller
by symbol or through the loaded GNU unwind index. When ranges have
equal sizes, the [matcher](../verification/LinkReferenceDynamicRuntimePositions.lean)
checks the fixed instruction bytes and requires a unique result. The
code outside the original relocation fields and supported rewrites must
agree with the inputs. Other relocation targets have their own checks.

[The decoder](../verification/LinkReferenceDynamicRuntimeRelax.lean)
checks register selection, immediate fields, fixed GOT words and
TPOFF64 requests for sized executable definitions. GNU ld can leave a
loader-written word where Bald uses an immediate. For LD, one linker
can subtract the aligned size when computing the module base while
another applies the adjustment to every DTPOFF32 field. The same rule
applies to a module-base descriptor. The check uses one adjustment
across all the module-base instructions and offset fields.

[The proofs](../verification/LinkReferenceDynamicRuntimeTlsProofs.lean)
give equal TP-relative offsets in whichever placements the two readers
accept. They cover compatible schedules with the physical widths and
the executable TPOFF64 rule, including changes to unrelated PLT slots.

[Provider lookup](../verification/LinkReferenceDynamicRuntimeProviders.lean)
compares the winning SONAME, object offset and size, module alignment,
file-backed bytes and zero-fill extent. It preserves the order of direct
dependencies and checks the physical TLS requests on both sides. A GD
or descriptor sequence can become an IE access. A GOT call to a local
function can become a direct call to that same function. The check also
accepts an executable with no PT_TLS of its own.

[The import proofs](../verification/LinkReferenceDynamicRuntimeImportProofs.lean)
follow each loaded operand to the selected module and offset. They cover
all bytes of the variable in each fresh thread, including isolation from
writes to other blocks. The two loaders can assign different IDs and
static offsets. The GD call must reach the versioned resolver slot.
The proof assumes the ABI behavior of the external resolver. Ordinary
relocations can have any compatible actions with their physical widths.

## TLS imports at process startup

A [glibc PIE](../verification/LinkReferenceDynamicTlsStartup.lean) can
combine definitions in the executable with strong TLS imports from direct
[leaf providers](#dynamic-providers) and [libraries with functions](#importing-tls-and-functions-together).
Use the same linker options and
[access models](#dynamic-consumers) as for a shared consumer. The PIE
may omit its own TLS entirely. The interpreter supplies the module IDs
and offsets for imports. Regular definitions keep their link-time offsets.

```sh
echo '__thread int shared = 37;' | gcc -O2 -fPIC -x c -c -o shared.o -
echo 'extern __thread int shared; int main(void) { return shared+5; }' |
    gcc -O2 -fPIC -x c -c -o read-main.o -
"$ref" -o state.so -shared -soname state.so shared.o
"$ref" -o read-main -rpath '$ORIGIN' -pie --dynamic-linker /lib64/ld-linux-x86-64.so.2 --glibc read-main.o state.so
./read-main || test "$?" = 42
python3 verification/link_libc_tls_imports.py "$ref" --bald target/debug/bald-elf
```

Startup accepts libc calls, direct TLS and ordinary dependencies and the loader's
GD helper. The [proofs](../verification/LinkReferenceDynamicTlsStartupProofs.lean)
connect the physical entry to main and the versioned libc call. They also
check that any relocation schedule matching the decoded locations and
widths, including two-word descriptors, leaves the executable's local-exec
and initial-exec offsets intact throughout any modeled PLT call history.

[The replay](../verification/link_libc_tls_imports.py) uses both GCC
and Clang and compares with GNU ld and Bald. Startup and shutdown
callbacks, main and a pthread access initialized and zero-filled storage
across two providers and the executable. Other cases import just one
symbol via GD, IE or TLSDESC. The tests cover lazy, immediate and
uncached binding, RELRO, packed relative relocations, version requirements
and damage to the startup code, template, slots and relocation records.

## Exceptions with imported TLS

The same `--glibc` command accepts C++ objects with exception tables.
For Rust or a [mixed program](link-unwind.md#unwinding-between-rust-and-c),
add `--rust-std LIBSTD` and make that shared library available at run time.
Place the TLS providers after the regular objects. They must be direct
dependencies. The language runtimes keep their usual ABI requirements.

In these callers the older audit recognizes both a load of a versioned
C++ type address from the GOT and a direct LEA of a COPY destination.
The [operand check](../verification/LinkReferenceDynamicRuntimeAbi.lean)
requires the same register, the ABI type and its full copy width.
[The proof](../verification/LinkReferenceDynamicRuntimeAbiProofs.lean)
relates the loaded instruction to the address supplied by the binder.

Clang can also choose a type with a conditional GOT load. The
[decoder](../verification/LinkReferenceDynamicCmovProofs.lean) accepts
64-bit CMOVE and CMOVNE with plain GOTPCREL and a RIP-relative source.
The comparison preserves the condition and destination register.
The processor reads the source even when the condition is false.
In that case the register keeps its previous value. A direct LEA
would lose this behavior. For adjacent complementary moves into
the same register the [selection proof](../verification/LinkReferenceDynamicCmovProofs.lean)
derives the chosen type address from the zero flag, independently
of the register's prior contents.

The [reader](../verification/LinkReferenceDynamicTlsLanguage.lean)
checks the exception records, type descriptors and destructor handle
against the same physical symbol indices and relocation list as the
TLS accesses. It accounts for both words of a TLSDESC write.
[The proofs](../verification/LinkReferenceDynamicTlsLanguageProofs.lean)
follow the PC index to the FDE, its CIE, the personality slot and the
language-specific data. A typed handler reaches the versioned type
import or the retained local descriptor. The pointer registered with
`__cxa_thread_atexit` agrees with the private self pointer after rebasing.
The caller supplies the ordinary relocation values. These results hold
through any modeled history of lazy calls in the same memory that
`TlsUse.Runtime.initialized` uses for the TLS lookup.

[Handler selection](../verification/LinkReferenceDynamicTlsActions.lean)
uses the FDE's signed displacement to read the action bytes in that
same memory. For a selected imported C++ type the proof follows the
selector to the versioned symbol, relocation and installed pointer.
For a user class it follows the public, unambiguous path through
the loaded descriptors to the base subobject.
For Rust it bounds the rebased landing pad by the function extent
and recovers its call-site entry.

[The replay](../verification/link_libc_tls_unwind.py) links a provider
with initialized and zero-filled counters. A C++ destructor updates one
and a Rust `Drop` updates the other through a C helper. The main thread
and a pthread check their values and compare pointers obtained via GD,
IE and TLSDESC. Another executable compares IE and TLSDESC addresses
during a [nested base catch](link-unwind.md#multiple-inheritance) and
checks the value again in a thread-local destructor at exit. The tests
repeat with GNU ld and Bald and reject a descriptor moved onto a frame,
an exception table, a personality pointer, a base descriptor or the
destructor handle.

[The pointer replay](../verification/link_libc_tls_pointer.py) throws
a pointer to a provider's thread-local `char16_t` and then `nullptr`.
A pointer-to-const handler checks the cleanup and the thread's
address through GD, IE and TLSDESC on both threads. The replay
switches the GCC and Clang translation units and mutates the
conditional moves, the handler type and the descriptor destination.

```sh
python3 verification/link_libc_tls_unwind.py "$ref" --bald target/debug/bald-elf --clang clang
python3 verification/link_libc_tls_pointer.py "$ref" --bald target/debug/bald-elf --clang clang
```

## The same results without a profile

The theorems above are about files of the older command, whose profile lists every section and symbol.
These modules prove them for any planned `SystemLink.Image` on x86-64, and for any file that
[compares equal](system-link.md#comparing-other-linkers) to one:

- [`SystemLinkScanProofs`](../verification/SystemLinkScanProofs.lean): each relocation has the entries that it needs, so `Linked` holds for every
  finished file (`linked`).
- [`SystemLinkTls`](../verification/SystemLinkTls.lean): an entry finds the address of its variable in any thread (`entry_reaches`). `Modules` has
  what the loader decides, namely module numbers and the place of each block.
- [`SystemLinkTlsAccess`](../verification/SystemLinkTlsAccess.lean) and [`SystemLinkTlsLocal`](../verification/SystemLinkTlsLocal.lean): the same for the code of our own files, by each access model
  (`access_reaches`, `local_reaches`, `exec_reaches`), and for calls, exports and initial values.
- [`SystemLinkTlsForms`](../verification/SystemLinkTlsForms.lean): running rewritten code gives the same address.
- [`SystemLinkCompareThread`](../verification/SystemLinkCompareThread.lean) and [`SystemLinkTlsCompareProofs`](../verification/SystemLinkTlsCompareProofs.lean): each access that a comparison follows in another
  linker's file finds its variable (`found_finds`), and two such files use the same one (`equivalent`).
- [`SystemLinkTlsScope`](../verification/SystemLinkTlsScope.lean): a plan as input to the check of the [library search](#ordinary-dependencies-alongside-tls), which now takes any
  program.

They assume that the loader keeps to `Modules.Answers`: the search finds what the hash tables say, and `__tls_get_addr` and the
descriptor resolvers return what glibc's do. A weak variable that is absent from the link has no address, so `equivalent` leaves it out.

`SystemLinkThreadMain FILE [--with=LIBRARY]... [--against=LIBRARY]... ARGUMENT...` follows the accesses and the library search of another
linker's file and of our own link of the same command. `--with=` names our libraries, `--against=` those of the other file. Libraries
that are not named belong to the system, and it assumes that they supply what the others need.
[The test](../verification/system_link_threads.py) uses files from GNU ld, LLD and Bald.

This table has each theorem that depended on the profile. The modules' names start with `LinkReferenceDynamic`.
Those on exceptions are in [the roadmap](lean-linker-roadmap.md#stream-111-unwinding-proofs).

| Old theorem | New theorem |
| --- | --- |
| `TlsConsumerProofs`: `linked`, `TlsLocalProofs`: `linked`, `TlsProofs`: `linked`, `TlsStartupProofs`: `linked` | `linked` |
| `TlsConsumerProofs`: `access`, `TlsLocalProofs`: `moduleRow`, `TlsStaticProofs`: `staticRow` | `access_entry`, `slot_asks`, `module_asks` |
| `TlsConsumerProofs`: `resolver`, `indirectResolver`, `TlsLocalProofs`: `resolver`, `directCall`, `indirectCall`, `TlsCallProofs`: `pltTarget`, `gotTarget` | `call_entry`, `call_lands`, `indirect_loads`, `indirect_imports` |
| `TlsConsumerProofs`: `intact`, `packedInstruction` | `code_kept` |
| `TlsConsumerProofs`: `isolated` | `relocations_apart`, `entries_apart` |
| `TlsRuntimeProofs`: `delivered`, `initialized`, `TlsLocalProofs`: `address`, `initialized`, `active`, `installed`, `TlsLocalRuntime`: `deliveredGD`, `tupleLoaded`, `TlsStaticProofs`: `staticByte`, `staticInstalled`, `staticRead` | `access_reaches`, `entry_reaches`, `starts`, `slot_still` |
| `TlsLocalRuntime`: `delivered`, `TlsLocalProofs`: `moduleId` | `local_reaches`, `module_asks` |
| `TlsStartupProofs`: `initialAddress`, `localAddress`, `field` | `access_reaches`, `exec_reaches` |
| `TlsStartupProofs`: `startup`, `firstSlot` | `Facts.start` with `indirect_imports`, `call_goes`, `first_call` |
| `TlsLanguageProofs`: `registration` | `place_reaches`, `pointer_loaded` |
| `TlsLanguageProofs`: `part`, `ordinaryWord`, `TlsMemory`: `source`, `unchanged` | `code_kept`, `constant_loaded`, `pointer_loaded`, `slot_loaded`, `View.settled` |
| `TlsProofs`: `exported`, `TlsPublicProofs`: `declared`, `TlsPackProofs`: `symbol` | `symbol_place`, `symbol_published` |
| `TlsProofs`: `template_bytes`, `TlsPackProofs`: `initialized`, `zero`, `aligned` | `data_starts`, `zero_starts` |
| `TlsPublicProofs`: `resolution`, `singleton`, `unique`, `preempted` | `name_finds`, `own_home`, `home_found`, `preempted` |
| `TlsRelaxProofs`: `relaxed` | `lowered_loaded`, `lowered_installed`, `program_general` |
| `RuntimePrivateProofs`: `privateSite`, `paired`, `RuntimeStaticProofs`: `staticSite`, `pairedStatic`, `TlsCompareProofs`: `caller` | `Section.complete`, `Threads.complete` |
| `TlsCompareProofs`: `preserved`, `target`, `stored` | `code_loaded`, `number_loaded`, `leads_loaded` |
| `TlsCompareProofs`: `loadedBody` | `Agreement.section_loaded` |
| `TlsCompareProofs`: `delivered`, `RuntimeTlsProofs`: `observed`, `RuntimePrivateProofs`: `lookupWords`, `privateGD`, `privateLD`, `RuntimeStaticProofs`: `descriptorOffset`, `relaxedGD`, `staticRead` | `found_finds`, `found_block`, `found_sum`, `found_load`, `found_stored`, `general_returns` |
| `TlsCompareProofs`: `resolver` | `called_lands` |
| `TlsCompareProofs`: `equivalent`, `RuntimeTlsProofs`: `sameOffset` | `same_variable`, `equivalent` |
| `RuntimeTlsProofs`: `sameTemplate`, `imageBytes`, `initialized`, `RuntimePrivateProofs`: `templateByte`, `privateByte`, `initialized`, `RuntimeStaticProofs`: `staticInitial` | `part_starts`, `same_start` |
| `TlsCrtProofs`, `TlsScopeProofs`: all | The same names. They now take any `Dependencies.Program` |

`sameTemplate` said that both files have equal templates. Linkers can place the sections of one in different orders, so
`same_start` says it for each input section at its own place.
