# Dynamic ELF output from Lean

This is the profile-based linker with its own small option set. To use
the real `libc.so.6`, the C startup files and the command that `gcc`
passes to its linker, see [system links](system-link.md).

For thread-local variables, see [dynamic TLS providers](link-tls.md#dynamic-providers),
[TLS consumers](link-tls.md#dynamic-consumers),
[public definitions in code-bearing libraries](link-tls.md#public-tls-in-a-shared-library) and
[local-dynamic access](link-tls.md#local-dynamic-access).

[LinkReference.Dynamic](../verification/LinkReferenceDynamic.lean) builds
Linux x86-64 shared objects and dynamic position-independent executables
from one or more ELF relocatable objects and an ordered list of shared libraries.
Supply a SONAME and optionally a default symbol version for a library.
An ET_DYN file with DF_1_PIE set can serve as an executable or
`--host`. The [admission checks](../verification/LinkReferenceDynamicAdmission.lean)
reject it as a shared dependency even with a SONAME and exported
functions. The [replay](../verification/link_dynamic_admission.py)
replaces a working DSO with such a PIE and checks direct, transitive
and repaired links against glibc.
For a PIE, supply an interpreter and define _start in .text or select
[glibc startup](link-tls.md#glibc-startup) for a C main,
[C++ exception handling](link-unwind.md#c-exceptions-in-a-pie) or
[Rust panic handling](link-unwind.md#rust-panics-in-a-pie).
The producer writes ELF headers, load segments, payloads, hash tables, dynamic symbols and strings, the dynamic directory and the
section table. File offsets double as addresses before rebasing.
The read-only tables, executable code and writable data start on
separate pages. The stack is non-executable.

## Run it

Use the pinned Lean and Rust toolchains on Linux x86-64 with GNU
binutils, LLD, GCC and G++.
The example includes the optional comparison with Bald. Build it first
with `cargo build --locked -p bald-elf` or omit each `--bald PATH` pair.

```sh
export LEAN_PATH=$(mktemp -d)
(cd verification && python3 ../scripts/compile-lean.py --deps \
    --exe LinkReferenceDynamicMain LinkDeltaDynamicProofs LinkReferenceDynamicAgreement \
    LinkReferenceDynamicDataProofs LinkReferenceDynamicVersionProofs LinkReferenceDynamicPathProofs DynSearchVerify \
    LinkReferenceDynamicLibcProofs LinkReferenceDynamicLibcScope LinkReferenceDynamicPackProofs \
    LinkReferenceDynamicGotProofs LinkReferenceDynamicCompareGotProofs LinkReferenceDynamicCompareLocalProofs \
    LinkReferenceDynamicProgramProofs LinkReferenceDynamicChainEffects LinkReferenceDynamicCopyProofs LinkReferenceDynamicHostProofs LinkReferenceDynamicResolverExecutionProofs \
    LinkReferenceDynamicExitProofs LinkReferenceDynamicCompareScopeProofs LinkReferenceDynamicComparePointersProofs \
    LinkReferenceDynamicZeroProofs LinkReferenceDynamicLocalProofs LinkReferenceDynamicProtectionProofs LinkReferenceDynamicHashProofs \
    LinkReferenceDynamicFixedProofs LinkReferenceDynamicVisibilityProofs LinkReferenceDynamicWeakProofs LinkReferenceDynamicSymbolicProofs \
    LinkReferenceDynamicSelectionProofs LinkReferenceDynamicArrayProofs LinkReferenceDynamicVersionScriptProofs)
ref="$LEAN_PATH/LinkReferenceDynamicMain"
echo 'long count = 17;' | gcc -x c -fPIC -c -o count.o -
"$ref" -o count.so -shared -soname count.so count.o
"$ref" --check count.so -shared -soname count.so count.o
echo 'extern long count; long *ptr = &count;' | gcc -x c -fPIC -c -o ptr.o -
"$ref" -o libcount.so -shared -soname libcount.so --version COUNT_1 count.o
"$ref" -o libptr.so -shared -soname libptr.so ptr.o libcount.so
LD_LIBRARY_PATH=. python3 -c 'import ctypes as c; print(c.POINTER(c.c_long).in_dll(c.CDLL("./libptr.so"), "ptr")[0])'
python3 verification/link_dynamic.py "$ref" --bald target/debug/bald-elf
python3 verification/link_dynamic_versions.py "$ref" --bald target/debug/bald-elf
python3 verification/link_dynamic_path.py "$ref" --bald target/debug/bald-elf
```

For a freestanding executable calling a Lean-linked library, continue
in the same directory. The caller uses the return value as its exit code.

```sh
echo 'int answer(void) { return 42; }' | gcc -O2 -x c -c -fPIC -fno-asynchronous-unwind-tables -o answer.o -
"$ref" -o libanswer.so -shared -soname libanswer.so --version ANSWER_1 answer.o
as --64 -o start.o <<'EOF'
.text
.globl _start
_start:
  call answer@PLT
  mov %eax, %edi
  mov $60, %eax
  syscall
EOF
"$ref" -o app -rpath '$ORIGIN' -pie --dynamic-linker /lib64/ld-linux-x86-64.so.2 start.o libanswer.so
status=0
./app || status=$?
test "$status" = 42
"$ref" -o eager -z now -pie --dynamic-linker /lib64/ld-linux-x86-64.so.2 start.o libanswer.so
status=0
LD_LIBRARY_PATH=. ./eager || status=$?
test "$status" = 42
ld.bfd -o other --enable-new-dtags -rpath '$ORIGIN' -pie --dynamic-linker /lib64/ld-linux-x86-64.so.2 start.o libanswer.so
"$ref" --compare-plt other -rpath '$ORIGIN' -pie --dynamic-linker /lib64/ld-linux-x86-64.so.2 start.o libanswer.so
```

### Rebuild from a previous image

After editing the inputs, add `--repair PREVIOUS` before `-o NEW`. For
example, continue the first example with

```sh
echo 'long count = 19;' | gcc -x c -fPIC -c -o count.o -
"$ref" --repair count.so -o next.so -shared -soname count.so count.o
"$ref" --check next.so -shared -soname count.so count.o
python3 verification/link_dynamic_repair.py "$ref"
python3 verification/link_language_history.py "$ref" target/debug/bald-elf
```

As for a fresh link, the destination must be new. The previous file can
be any byte string. [The repair writer](../verification/LinkDeltaDynamic.lean)
recomputes the layout, applies a [sparse queue](link-history.md#incremental-elf-writes-in-lean)
to the resized predecessor and reruns the current loader audit, including
when the queue is empty. The reported store count describes in-memory
operations. The CLI writes the complete checked result to the new path.
The same command supports ordinary DSOs and PIEs, TLS providers, TLS
consumers, local-dynamic TLS, glibc startup, executables combining local
and imported TLS, and shared libraries with C++ or Rust exception handling.

[The exception histories](../verification/link_language_history.py) link
each caller once. The first receives a different base-class field from an
exception thrown by the library. The second checks cleanups on two threads
and returns a changing Rust panic payload through C++ frames. Each edit
must give the same results with cold Bald, incremental Bald and repaired
Lean libraries under default, eager and uncached binding. The repaired
bytes must match a separate fresh Lean link. Reusing the same request
after damaging the unwind index must restore that index. These are live
runtime tests. The file equivalence theorem below does not model language
exception handling.

[The project theorem](../verification/LinkDeltaWorkspace.lean) proves
that each finite sequence of edits gives the same complete files and
diagnostics as rebuilding from scratch. Each edit gets the entire set
of files from the preceding step. It can choose a different output,
change the layout or read any earlier library. A refusal changes no file.
[Ordinary requests](../verification/LinkDeltaRequest.lean) specialize this
to the reference linker's multi-object input selection, version scripts,
as-needed policy, direct dependencies and runtime-only providers.
[Native history replay](link-dynamic-history.md) compares repaired Bald
images against the independent Lean tree, including after a null hit.

### Calling the library from C

On glibc 2.34 or later, the same library works with an ordinary
`main`. This executable prints `answer=42` and returns 42.

```sh
gcc -O2 -fPIE -x c -c -o main.o - <<'EOF'
#include <stdio.h>
extern int answer(void);
int main(void) {
    int result = answer();
    printf("answer=%d\n", result);
    return result;
}
EOF
"$ref" -o client -rpath '$ORIGIN' -pie --dynamic-linker /lib64/ld-linux-x86-64.so.2 --glibc main.o libanswer.so
"$ref" --check client -rpath '$ORIGIN' -pie --dynamic-linker /lib64/ld-linux-x86-64.so.2 --glibc main.o libanswer.so
status=0
./client || status=$?
test "$status" = 42
python3 verification/link_dynamic_app.py "$ref" --bald target/debug/bald-elf
python3 verification/link_dynamic_c.py "$ref" --bald target/debug/bald-elf
```

[The startup linker](link-tls.md#glibc-startup) accepts application
libraries and more regular C objects after the first object. Use
`--runtime` for indirect dependencies. System ABI dependencies appear first, followed by all
direct application libraries in argument order. The executable can
call functions in those direct inputs using PLT32, including specific
versions named with `.symver`. The [Rust profile](link-unwind.md#rust-panics-in-a-pie)
also accepts indirect GOT calls with `--glibc --rust-std LIBSTD`.
Both modes support `-o` and `--check`.

An imported PLT32 branch in a PIE can also be a near conditional jump
(`0f 80` through `0f 8f`). Clang 18 uses this form for a tail call to
`abort` from a thread-local destructor. The reader requires the usual
−4 addend and keeps both opcode bytes clear of neighboring relocations.
[The replay](../verification/link_libc_tls_unwind.py) exercises taken
and fallthrough paths with and without a TLS dependency.

For ordinary [C startup](../verification/LinkReferenceDynamicLibcObjects.lean),
the input defining `main` can appear anywhere among the objects. The
entry stub precedes the packed code. Its import takes the first PLT
entry even if a different file supplies the first call. Compiling with
`-fPIC` requests GOT indirection for imported data. Compiling with
`-fPIE` can instead produce direct PC32 accesses that need
[COPY relocations](#copy-relocations-in-a-pie). The reference also
handles `-fno-plt`, initialized pointers and versioned data. The [C replay](../verification/link_dynamic_c.py)
uses an initialized pointer into an imported array, updates one element,
then calls through a versioned dependency and prints the result. It
checks both input orders against GNU ld and Bald, with and without
preloads replacing the array and the direct and indirect callees.

[The application check](../verification/LinkReferenceDynamicLibcDeps.lean)
removes the system ABI edges from the executable's dependency list
for discovery. The supplied libraries must resolve their own
dependencies within this group. They cannot take the SONAME of libc,
libstdc++, libgcc_s or the specified Rust standard library.
[The proofs](../verification/LinkReferenceDynamicLibcDepsProofs.lean)
connect each application's decoded JUMP_SLOT or GLOB_DAT request
to its name, version and selected provider in breadth-first order.
Every reachable library's PLT calls resolve in this scope after any
modeled binding history.

The [runtime scope proofs](../verification/LinkReferenceDynamicLibcScope.lean)
give a sufficient condition for adding host libraries or preloads.
For the requested name, the ordered lookup rows must be identical,
including versions and modeled addresses. Symbols of other names can
appear anywhere. Given successful initial relocation in that scope,
each application PLT call still reaches the selected definition after
any call history. The same holds for PLT calls inside application
libraries and for the address in each application GLOB_DAT word.
An initialized pointer contains that address plus its addend, modulo
2^64. System ABI definitions remain external.

[The application replay](../verification/link_dynamic_app.py) uses
a C client calling two versions of a function through a wrapper with
a versioned dependency of its own. A C++ destructor and a Rust
`Drop` implementation call the wrapper during both normal return and
unwinding. The replay uses the repository's pinned rustc, checks actual
glibc bindings and compares output and exit status with GNU ld and Bald.
In each language, preloading an unrelated definition keeps the answer
at 42. Overriding `op@APP_2` changes it to 33 and overriding the indirect
dependency `step@STEP_1` changes it to 66.

### COPY relocations in a PIE

An ordinary C or freestanding PIE can refer directly to data in a
supplied library. For example, after building the `count` library,
compile a reader with GCC on x86-64.

```sh
echo 'extern long count; int main(void) {return count;}' | gcc -O2 -fPIE -x c -c -o reader.o -
"$ref" -o reader -rpath '$ORIGIN' -pie --dynamic-linker /lib64/ld-linux-x86-64.so.2 --glibc reader.o libcount.so
readelf -Wr reader
python3 verification/link_dynamic_copy.py "$ref" --bald target/debug/bald-elf
```

The [input pass](../verification/LinkReferenceDynamicCopyInput.lean)
groups PC32 data imports by provider and source address. A single COPY
fills aligned BSS large enough for the longest alias. GOT uses, pointers
and direct references in other inputs share that storage. The executable
also publishes winning default object aliases referenced only by the
provider. Regular definitions and earlier providers keep precedence.
Each alias retains its own size, binding and version from Verneed.
Protected, empty, ambiguous or unmapped COPY sources fail the check.

The [mixed reader](../verification/LinkReferenceDynamicExtended.lean)
checks variable-sized storage alongside RELA, RELR and lazy PLT slots.
It uses the same external glibc startup contract for ordinary C.
The [proofs](../verification/LinkReferenceDynamicCopyProofs.lean)
establish the rebased displacement, physical COPY record, source
lookup excluding the executable and reverse lookup including it.
For every [eligible alias](../verification/LinkReferenceDynamicCopyAlias.lean),
the proofs also establish its published address, both selections and
the value of every byte within its extent after any modeled call history.
The [storage proofs](../verification/LinkReferenceDynamicCopyStorage.lean)
show that two published COPY names have the same destination exactly when
their source addresses and providers agree. Otherwise their destination
ranges are disjoint.

The [alias replay](../verification/link_dynamic_copy_alias.py) checks
writes through either name, earlier definitions, weak names and different
sizes. Two versions of `count` share one COPY when they name the same
storage in one library. The test also checks separate storage in one
library and equal symbol values in two different libraries. The
[COPY replay](../verification/link_dynamic_copy.py)
checks two copies, a self-pointer, writes visible inside the provider,
existing BSS, repair, eager and lazy calls, and damaged files. This path
covers application data in supplied DSOs and excludes dynamic TLS,
Rust startup and exception tables in the executable.

### GNU indirect functions

A public `STT_GNU_IFUNC` definition names executable resolver code.
For example, the following shared object makes `dlsym` return the
implementation chosen by `choose`.

```sh
cat > dispatch.c <<'C'
static int impl(void) { return 42; }
static int (*choose(void))(void) { return impl; }
int answer(void) __attribute__((ifunc("choose")));
C
gcc -O2 -fPIC -c dispatch.c -o dispatch.o
"$ref" -o dispatch.so -shared -soname dispatch.so dispatch.o
readelf --dyn-syms -W dispatch.so
python3 -c 'import ctypes; print(ctypes.CDLL("./dispatch.so").answer())'
python3 verification/link_dynamic_ifunc.py "$ref" --bald target/debug/bald-elf
```

The [dependency reader](../verification/LinkReferenceDynamicProvider.lean)
accepts a function request for an IFUNC and preserves the provider's
type for lookup. The selected definition determines whether the loader
uses a direct address or invokes a resolver. This permits preemption by
an ordinary function. The writer uses named JUMP_SLOT, GLOB_DAT and
absolute relocations for preemptible calls, address loads and pointers.

A local, hidden or symbolically bound resolver and a definition in the
executable take the [local path](../verification/LinkReferenceDynamicIndirect.lean).
Calls reach a tail jump through a shared GOT word. A RIP-relative LEA
of the function becomes a load from that word. Data pointers have
their own slots. The ordinary data words precede the rows that can
invoke a local resolver, so the resolver can read a global through
the GOT. Each local slot gets an explicit symbol-free IRELATIVE after
the other non-PLT dynamic relocations, even when packing RELR.

The [structural proof](../verification/LinkReferenceDynamicResolverStability.lean)
preserves a checked group's order and write safety for any resolver
return function. The [binding proofs](../verification/LinkReferenceDynamicResolverProofs.lean)
connect the physical rows, instruction displacements and slot contents
to immediate results or the first lazy binding event. The ordinary
`--check` command needs no assumptions about a particular return value.

To compute those values from the linked code, add a caller to the
example above and give the [interpreter](dyn-machine.md) a per-resolver
instruction budget.

```sh
echo 'extern int answer(void); int call(void) { return answer(); }' |
    gcc -O2 -fPIC -fplt -x c -c -o call.o -
"$ref" -o call.so -shared -soname call.so call.o dispatch.so
"$ref" --check-resolvers call.so 32 -shared -soname call.so call.o dispatch.so
```

The [execution checker](../verification/LinkReferenceDynamicResolverExecution.lean)
runs all eager jobs in reverse discovery order, preserving relocation
order within each file. By default, it then demands each delayed IFUNC
once. Add `--bind-not` immediately after the budget to model
`LD_BIND_NOT=1`. Each delayed call reruns its resolver and leaves the
stub in place. Eager relocations still install their results. Repeat
`--bind-site SITE` after the budget and optional policy to supply an
ordered sequence of decimal site addresses, including repetitions.
Each line reports `eager`, `lazy`, `cached` or `uncached`, then the
site, resolver PC, returned target and final stored word in decimal.
The root uses bias zero. The first dependency snapshot uses 2^32.
Each subsequent one adds 2^32. A PIE host uses 2^45. The checker
requires at least one invocation and a checked host for a plugin
with open imports.

The [proofs](../verification/LinkReferenceDynamicResolverExecutionProofs.lean)
derive the PC from an IRELATIVE addend or a selected definition, the
return from the instruction trace and the installed word from that
return and any relocation addend. They cover uncalled stubs, first
calls and cached targets. For uncached calls, each occurrence has
its own execution starting with the effects of its actual prefix.
This checks resolver execution within the
[modeled instructions and scheduling rules](dyn-machine.md#execution-boundary).
It does not run each returned implementation or reconstruct a live
host's already relocated pointers. Structural checks remain available
for resolvers outside that instruction set.

The [glibc replay](../verification/link_dynamic_ifunc.py) covers
versioned definitions, preloads, eager and lazy binding, COPY, RELR and
repairs. The [stateful comparison](../verification/link_dynamic_resolvers.py)
uses two versioned names for one resolver, varied call order, a pointer
addend, a transitive caller and providers from Lean, Bald, GNU ld and
LLD. It compares invocation counts, the implementation reached at
each delayed call and the live slot values after normalizing each
load bias, with and without `LD_BIND_NOT`.

### Other runtime checks

The [replay](../verification/link_dynamic.py) can also run without
`--bald`. It checks a writable aligned data export using glibc through
Python ctypes, compares a GCC function and multiple data symbols with
GNU ld and optionally Bald in fresh processes, checks determinism and
rejects damage to both hash tables, SONAME, symbol size and data.
Two providers export the same name. Reversing their order changes
the selected address. The replay checks positive and negative addends,
a consumer that defines and requires versions, successful and failed
`dlvsym` lookups, mismatched providers, and links with GNU ld and
Bald on either side of the shared-library boundary.
The PIE case makes three calls through two slots and includes an
ordinary data relocation. A third slot belongs to an unreachable call
after the exit syscall. Only eager binding resolves that slot. The
replay checks exit codes against GNU ld and Bald and counts actual
glibc bindings with lazy, eager and uncached resolution. It also tests
a GCC caller in a second shared object and rejects altered code,
resolver words and relocation indices.
A versioned diamond links two wrappers that share one provider and
checks the executable's direct dependencies. The negative controls
include a replacement provider with the expected version but a missing
function. Both image modes of `scripts/check-relr-proof.sh` include
the replay. The dynamic axiom audit covers the reference linker proofs.

## Regular objects

The ordinary shared object and freestanding PIE modes take a regular
object first. Then list any number of regular objects and direct
libraries, in any order. For example, continue the data example above
with both definitions in one library.

```sh
"$ref" -o pair.so -shared -soname pair.so ptr.o count.o
"$ref" --check pair.so -shared -soname pair.so ptr.o count.o
python3 -c 'import ctypes as c; print(c.POINTER(c.c_long).in_dll(c.CDLL("./pair.so"), "ptr")[0])'
python3 verification/link_dynamic_objects.py "$ref" --bald target/debug/bald-elf
python3 verification/link_dynamic_got.py "$ref" --bald target/debug/bald-elf
python3 verification/link_dynamic_local.py "$ref" --bald target/debug/bald-elf
python3 verification/link_dynamic_visibility.py "$ref" --bald target/debug/bald-elf
python3 verification/link_dynamic_weak.py "$ref" --bald target/debug/bald-elf
python3 verification/link_dynamic_needed.py "$ref" --bald target/debug/bald-elf
```

The [reader](../verification/LinkReferenceDynamicObjects.lean) resolves
regular definitions across the whole batch before consulting the libraries.
A public function defined in a different object still uses a PLT entry
in a DSO. A data pointer still gets a dynamic relocation. Both allow
interposition. A versioned reference can select a non-default definition
in another input. The replay uses GCC and Clang with separate function
and data sections, reverses input order, checks binding against GNU ld
and Bald and preloads a replacement definition.

[Placement](../verification/LinkReferenceDynamicPack.lean) uses the file
ordinal and section index together. It packs the .text, .rodata, .data,
.data.rel.ro and .bss families, including suffixed sections, at alignments up to 4096.
The [proofs](../verification/LinkReferenceDynamicPackProofs.lean)
establish input order, disjoint intervals, symbol offsets and loaded
bytes outside the relocation fields. Each supported .eh_frame record goes into
a common [search table](link-unwind.md#dynamic-images). C programs can
combine [thread-local storage](link-tls.md#tls-across-translation-units)
with those ordinary sections. Multiple [C++ objects](link-unwind.md#exceptions-across-translation-units)
can share a personality routine and type references. [Rust programs](link-unwind.md#rust-panics-across-codegen-units)
can also span multiple regular objects, with C frames between Rust
cleanups. A [TLS provider](link-tls.md#dynamic-providers) can pack definitions
from multiple regular objects. The defining library can also
[access its exports](link-tls.md#public-tls-in-a-shared-library) through
interposable relocations. A [glibc executable](link-tls.md#tls-imports-at-process-startup)
can use TLS from several of these providers alongside its own local definitions,
including [during C++ and Rust unwinding](link-tls.md#exceptions-with-imported-tls).

Ordinary .bss occupies the zero-filled end of the writable PT_LOAD.
Its alignment padding and contents contribute to the memory size only.
The [zero-fill proofs](../verification/LinkReferenceDynamicZeroProofs.lean)
locate each aligned input, show that none of its bytes has a file offset
and establish zero values after any modeled binding history, before
program writes. The replay loads a 16 MiB array in a file under 64 KiB,
then mutates its last element through an initialized pointer.

[Local binding](../verification/LinkReferenceDynamicLocal.lean) handles
PC32 fields in code and read-only data, including relative jump tables.
References to local labels use the defining file's section index. Within
a PIE the writer can also bind calls to regular definitions directly.
By default, absolute pointers in .data and .data.rel.ro become RELATIVE rows
whose addends include the target contribution's offset. The
[proofs](../verification/LinkReferenceDynamicLocalProofs.lean) recover
the signed PC-relative target at any bias from the bytes in memory after
loader writes. Each RELATIVE row adjusts the pointer exactly once in
every valid relocation order. A direct PC32 reference to an interposable
definition in a shared library is rejected.

## Packed relative relocations

Use `-z pack-relative-relocs` for a shared object or a PIE. The
[writer](../verification/LinkReferenceDynamicRelr.lean) sorts the even
addresses of local pointers in data, callback arrays and the GOT. It puts
each target address into its source word and encodes the sites with the
[RELR codec](relr-proof.md). Odd sites retain explicit RELA addends.
Symbolic relocations and PLT ordinals stay in their original tables.
With no eligible sites the writer omits .relr.dyn and its three tags.

`-z nopack-relative-relocs` cancels the GNU switch. The separate
`--pack-dyn-relocs=relr` and `--pack-dyn-relocs=none` settings select
the raw format when the GNU switch is off. For `--glibc` use the GNU
switch so the executable requests `GLIBC_ABI_DT_RELR` from libc.so.6.
The version requirement has no associated import. It applies even
when an individual executable has no eligible pointers.

The [proofs](../verification/LinkReferenceDynamicRelrProofs.lean) account
for every local pointer across the two tables. They recover the ordered
sites from the mapped bytes, check each implicit addend, bound the number
of words by the number of sites and establish one rebasing write per
pointer in every valid schedule. The [replay](../verification/link_dynamic_relr.py)
checks actual loaded pointers across Lean, Bald, GNU ld and LLD. It covers
full and partial bitmaps, gaps, an odd address, a shared GOT slot, callback
arrays and damage to tags, addends and bitmaps. The Rust and C++ replays
exercise packed vtables, type descriptors and exception handlers.

## Startup and shutdown

The ordinary DSO and PIE writers emit `.init_array` and `.fini_array`.
PIEs also accept `.preinit_array`. The writer uses the same numeric
priority order as the static linker and keeps input order for ties.
Each slot takes one ELF64 absolute reference to code. A local target
gets a RELATIVE relocation. A public interposable or imported function
gets a symbol relocation, including its version when present.
Optional imports cannot supply callbacks.

The [callback proofs](../verification/LinkReferenceDynamicArrayProofs.lean)
recover the arrays through PT_DYNAMIC and mapped bytes and connect every
slot to a local address or a resolved definition after PLT calls. The
[lifecycle model](../verification/DynLifecycle.lean) visits preinit and
init in order and fini in reverse. A custom `_start` remains responsible
for its own startup protocol. The glibc PIE uses `__libc_start_main`.

The [replay](../verification/link_dynamic_arrays.py) records callback
order in GCC and Clang programs linked with Lean, GNU ld and Bald. It
checks preloading, a versioned initializer, repeated opens and final
close, lazy and eager binding, and malformed inputs and images.

```sh
python3 verification/link_dynamic_arrays.py "$ref" --bald target/debug/bald-elf
```

## Scope and guarantees

The [section patcher](../verification/LinkReferenceDynamicPatch.lean)
replays fixed-width writes in a single array for code, TLS, indirect
operands and exception tables. The compiled implementation uses
[`FileHistory.materialize`](../verification/RelrFileHistory.lean)
when every write fits. `patched_eq` proves equality with the original
byte-wise write queue for any input and write order, including
overlapping fields. Out-of-range queues keep the original semantics.

Each exported name and version has a unique dynamic row. Visibility
on a declaration in another object also constrains the definition.
Hidden definitions stay out of the dynamic symbol table.
[Protected exports](../verification/LinkReferenceDynamicVisibilityProofs.lean)
remain discoverable through all emitted hash tables and bind locally inside
their own image. A non-default reference requires a regular definition.
The [replay](../verification/link_dynamic_visibility.py) checks public
lookup and preloaded replacements across all three linkers.

In ordinary shared objects, `-Bsymbolic-functions` binds regular function
definitions locally, including their addresses in saved pointers and
GOT slots. Data still permits interposition. `-Bsymbolic` covers both
classes and sets DF_SYMBOLIC. `-Bno-symbolic` restores the default.
The last switch wins. Imported functions still use the runtime scope.

The [proofs](../verification/LinkReferenceDynamicSymbolicProofs.lean)
show that affected exports remain public, with no runtime symbol
relocation targeting those definitions. When DF_SYMBOLIC or DT_SYMBOLIC
is present, the object's own matching definition has priority during
ordinary lookup. The comparison modes check this policy.
The [replay](../verification/link_dynamic_symbolic.py) combines a weak
function, data and a dependency under version scripts and preloads.

```sh
python3 verification/link_dynamic_symbolic.py "$ref" --bald target/debug/bald-elf
```

Locally bound GOT operands use [relative slots](../verification/LinkReferenceDynamicFixedProofs.lean),
one for each distinct output label and offset. These words follow the
symbolic GLOB_DAT slots. The proof shows the two regions are disjoint
and gives the value in each local word at any bias and relocation order.

The [ordinary reader](../verification/LinkReferenceDynamicPack.lean)
checks SHF_GROUP membership in both directions. Each grouped relocation
table belongs with its target. COMDAT selection removes later groups with
the same signature, including associated frame records, before packing.
[Collection](../verification/LinkReferenceDynamicGcOrdinaryProofs.lean)
keeps the other members of a live group even without explicit references.
Ordinary groups with no GRP_COMDAT bit participate only in collection.

GNU C++ inline variables can use STB_GNU_UNIQUE. A defined object with
this binding is strong after group selection. The writer preserves its
binding and sets the GNU OS/ABI marker. The [namespace replay](dyn-namespace.md)
checks the first selected definition across local groups. The
[tests](../verification/link_dynamic_unique.py) include weak inline
variables, grouped functions with unwind records, both input orders
and malformed groups. Relocations into .bss remain unsupported.

By default [import selection](../verification/LinkReferenceDynamicImports.lean)
retains every direct library as a DT_NEEDED entry in command order.
Each remaining strong import must have a use. In an executable or a
strict shared link it must also match a public definition in a direct
input. A bare name selects a default definition. An explicit
`name@VERSION` request always requires that version from a link-time
provider, even when it is non-default.

For each spelling, the [regular resolver](../verification/LinkReferenceDynamicWeak.lean)
prefers an ordinary strong definition, then COMMON storage, then
the first weak definition. Multiple ordinary strong definitions are an error.

[Tentative definitions](../verification/LinkReferenceDynamicCommon.lean)
from `-fcommon` inputs share the static resolver's allocation rule.
Each spelling receives the largest requested size and alignment independently.
The ordinary dynamic writer accepts power-of-two alignments up to a page.
A zero-length definition keeps size zero and reserves one addressable byte.
The linker places these objects after the packed .bss inputs, ahead of COPY
slots. Each tentative name has its own reserved section id during GC.
GNU archive search can upgrade tentative data to a strong data definition.
LLD's default lazy search keeps a satisfied tentative definition.

The [storage proofs](../verification/LinkReferenceDynamicCommonProofs.lean)
cover both maxima, ordinary overrides, live names, alignment, disjointness
and the initial zero value of every requested byte across lazy calls.
The [comparison](../verification/link_dynamic_common.py) exercises
shared objects, PIEs, libc startup, archive upgrades and repaired output.

A mandatory declaration makes a
shared import strong. An unversioned weak reference can remain unresolved.
The [proofs](../verification/LinkReferenceDynamicWeakProofs.lean) connect
the binding to the decoded dynamic symbol and show that a missing weak
definition leaves a zero GOT word after any call history. Code must test
for absence before calling. The [replay](../verification/link_dynamic_weak.py)
exercises both compilers with no provider, a versioned provider, regular
definitions and preloads.

Append `--runtime FILE ...` to supply additional library snapshots for
the loader. For example, if libwrap.so needs libcount.so, supply
`start.o libwrap.so --runtime libcount.so`. Only libwrap.so enters
the executable's DT_NEEDED list. Only reachable libraries enter the
loader's breadth-first lookup scope. The reader rejects missing
dependencies and duplicate SONAMEs. A runtime snapshot alone cannot
satisfy a direct import from start.o.

### Host-provided definitions in plugins

For ordinary shared objects the command defaults to `-z undefs`.
An unversioned reference with default visibility can stay undefined
until `dlopen`. Use `-z defs` or `--no-undefined` to require resolution at
link time. The last setting wins. A strong import keeps its global
binding. The writer emits neither a dummy definition nor a DT_NEEDED
entry for the executable. The library API still defaults to closed
links unless its caller requests `allowHost`.

The [plugin reader](../verification/LinkReferenceDynamicHost.lean) checks
each outstanding request and all other relocations. Pass `--host FILE`
to `-o` or `--check` to require compatible exports in that executable
or its startup libraries. Supply those libraries with `--runtime` or
as direct dependencies of the plugin. The [startup reader](../verification/LinkReferenceDynamicHostScope.lean)
walks the executable's DT_NEEDED edges in breadth-first order, checks
application version requirements and places that group before the
plugin and its new dependencies. A shared snapshot keeps its first
position. Unreachable snapshots never enter the scope. A weak request
can stay unresolved. Whenever the host
wins an import, including a weak request or an override of a linked
library, the checker verifies the selected definition's type and mapping.
In particular, a PLT or GOT call requires a function in executable memory.
The model assumes the host has started. The system C library, loader,
libdl and libpthread are external and cannot satisfy host obligations.
It assigns PIE hosts bias 2^45 and checks for overlaps. The
[startup replay](../verification/link_dynamic_host_scope.py) covers
transitive dependencies, interposition, reuse, wrong versions and
the effect of provider order on PLT and GOT calls. The [proofs](../verification/LinkReferenceDynamicHostProofs.lean)
recover the selected host definition and the actual pointer, GOT word
or PLT result after any supported history. Without a host the proof
identifies the remaining obligations.

[IFUNC plugins](../verification/LinkReferenceDynamicHostIndirect.lean)
use the same startup order. The mixed reader relocates the new files
once and leaves existing objects in place. Public resolvers and local
IRELATIVE slots can coexist with host data, callbacks and eager function
pointers. The host itself can export a resolver. The [proofs](../verification/LinkReferenceDynamicHostIndirectProofs.lean)
identify each pending strong import or recover its physical binding
after any supported call history. The [glibc replay](../verification/link_dynamic_host_ifunc.py)
includes a resolver reading host data through the GOT and rejects
repairs with absent or mistyped callbacks.

Use `-E` or `--export-dynamic` for a C host to publish its default-visible
definitions even with one input. The glibc profile includes `dlopen`,
`dlsym`, `dlerror` and `dlclose` at GLIBC_2.34. The
[replay](../verification/link_dynamic_host.py) crosses four host and
plugin linkers, tests shared state and callbacks in multiple binding
modes and rejects missing, hidden and wrong-type host definitions.
A collected data-only plugin publishes both an object pointer and a
callback. A host loads both with `dlsym` and calls the callback.
Supplying the host changes validation only. A repaired image undergoes
the same check even when the output bytes stay unchanged.

```sh
python3 verification/link_dynamic_host.py "$ref" --bald target/debug/bald-elf
```

### Selecting direct dependencies

In ordinary links, shared TLS consumers and C startup, put
`--as-needed` before a library to retain it only when it supplies an
outstanding strong reference.
Switch back with `--no-as-needed`. Both switches persist across inputs.
The writer distinguishes base names, explicit versions and non-default
exports. A weak reference can bind to a retained library without causing
its retention. A discarded file may still supply a runtime snapshot
for a transitive dependency.

For ordinary shared links and PIEs, an input without DT_SONAME supplies
the exact command-line path as its dependency name. This includes a
leading `./`, relative subdirectories and absolute paths. The
[reader](../verification/LinkReferenceDynamicAdmission.lean) associates
each occurrence with its bytes and path before selection, including
runtime-only and comparison inputs. A physical SONAME takes precedence.
The [replay](../verification/link_dynamic_soname.py) checks the names
and executes the result, including a repair after moving a provider.

`--flavor ld.bfd` (the default) considers regular inputs before each
library and strong imports of previously retained DSOs. A DSO import
does not add a direct edge to a library already named by a retained
DSO's DT_NEEDED. For example, if only wrapper.so calls a function in
leaf.so, GNU mode keeps leaf.so directly when wrapper.so did not record
that dependency. `--flavor ld.lld` considers all regular inputs and
ignores DSO-only demand. Put this option
first, before `-o` or `--check`. It controls demand ordering and
[version script](#version-definitions-and-imports) behavior. In the
data example above, count.so can be omitted if the definition comes
from count.o.

```sh
"$ref" --flavor ld.bfd -o local.so -shared -soname local.so ptr.o count.o --as-needed count.so
readelf -Wd local.so
```

The [selector](../verification/LinkReferenceDynamicSelection.lean)
retains the first needed occurrence of each SONAME. The
[proofs](../verification/LinkReferenceDynamicSelectionProofs.lean)
characterize the demand at each decision and connect the unique,
ordered names to the decoded dependency list. The
[replay](../verification/link_dynamic_needed.py) compares with GNU ld,
LLD and the corresponding Bald modes, including cases where the two
orders select different providers. The replay also checks DSO-only
imports across three libraries, discarded providers, weak imports and
the difference between a new direct edge and a runtime-only snapshot.

[Archive extraction](../verification/LinkReferenceDynamicArchives.lean)
validates the raw index before expanding versioned names for lookup.
GNU tries the exact spelling of a default alias before the base name.
LLD indexes a lazy default under its base name and keeps earlier
archives available to later objects. A pending call can therefore
extract a member before the next library supplies the same symbol.
[Proofs](../verification/LinkReferenceDynamicArchivesProofs.lean)
relate the lookup keys to the original index spelling and file slot.
The [replay](../verification/link_dynamic_archives.py) varies the
caller, both providers, all six input orders, the linker flavor and
retention policy. It checks acceptance, dynamic definitions, dependencies
and the actual call result in 432 combinations. Both implementations
can be present at runtime. The Lean GNU mode follows GNU ld. Bald's
GNU mode can additionally satisfy a remaining native reference from an
earlier archive. The replay checks this fallback independently by moving
the request to the archive and omitting any already discarded library.

For a broader check, pass `--all-definitions`. The archive and the
library independently provide strong or weak definitions of `answer`,
`answer@V`, `answer@@V`, `answer@W` or `answer@@W`. The caller asks for
`answer` or `answer@V`. The replay runs all 4,800 combinations, checks
each successful Lean link again with `--check` and executes the PIEs.

```sh
python3 verification/link_dynamic_archives.py "$ref" --bald target/debug/bald-elf --all-definitions
```

In a freestanding PIE, [export selection](../verification/LinkReferenceDynamicPieExports.lean)
uses versioned demands from reachable startup libraries. LLD also
records names from command-line libraries dropped by `--as-needed`.
GNU preserves explicit executable versions and LLD publishes regular
definitions without version tags. COPY rows keep their provider
requirements in both modes. A definition can satisfy a strong
or weak import or override a library definition. The entry point and
other symbols sharing a live section stay private unless needed.
`-E` or `--export-dynamic` publishes all visible definitions.
`--no-export-dynamic` restores the default. The
[proof](../verification/LinkReferenceDynamicPieExportProofs.lean)
relates these names to dependency reachability and shows that filtering
the regular definitions preserves each COPY relocation's symbol.

For ordinary DSOs, plugins and freestanding PIEs, `--gc-sections` uses
the [reachability graph](../verification/LinkReferenceDynamicGcOrdinary.lean)
to discard unreferenced contributions before packing. Roots include
public shared definitions, the executable entry, callback arrays,
retained sections and visible definitions used by loaded DSOs.
`--export-dynamic` adds all visible executable definitions. A live
relocation keeps its regular target through the original symbol number
or its selected version. Library selection repeats until the executable
roots required by the selected dependencies agree with the graph. The last
`--gc-sections` or `--no-gc-sections` wins. GNU mode evaluates
`--as-needed` before collection. LLD mode considers live name and
version pairs. A discarded reference can therefore keep a GNU dependency
without producing a dynamic relocation. To collect a link with the
objects from the example above, run

```sh
"$ref" --flavor ld.lld -o kept.so --gc-sections -shared -soname kept.so ptr.o --as-needed libcount.so
"$ref" --flavor ld.lld --check kept.so --gc-sections -shared -soname kept.so ptr.o --as-needed libcount.so
```

The [proofs](../verification/LinkReferenceDynamicGcOrdinaryProofs.lean)
trace regular edges and retain the exact live contributions and frames.
A dead strong reference in another input cannot strengthen a live weak
import. The [GCC and Clang replay](../verification/link_dynamic_gc.py)
checks PLT and GOT references, alias exports, version scripts, DSO
callbacks, dead imports, host bindings, repairs and damaged fields. For [host imports](#host-provided-definitions-in-plugins),
only live references need a definition. A discarded pointer to an
absent symbol leaves no host obligation. Checking against `--host` still
validates the executable when collection removes the last import.
The [joint replay](dyn-proof.md#checking-lean-and-bald-together)
also collects members selected from the original archive arguments.

For TLS, the selector obtains unversioned keys from the validated
definitions in each [leaf provider](link-tls.md#dynamic-providers).
A [library with both functions and TLS](link-tls.md#importing-tls-and-functions-together)
also offers its function names. A direct call can retain that provider
even when the TLS request names a different one. DT_NEEDED contains
each retained SONAME once in command order.
[The TLS replay](../verification/link_dynamic_tls_needed.py) compares
both input orders, competing definitions, repeated providers and forced
dependencies. It checks that the provider order in DT_NEEDED determines
the value read by the code, both in a DSO and in a glibc executable.

### Finding libraries at runtime

Use `-rpath DIRS` to supply a nonempty colon-separated search path.
The default `--enable-new-dtags` emits DT_RUNPATH. Use
`--disable-new-dtags` for DT_RPATH. Repeated paths are joined in order.
The GNU flavor removes repeated arguments and the LLD flavor keeps them.
For example, `-rpath '$ORIGIN/lib:$ORIGIN'` searches the lib subdirectory
and then the directory of the requesting file. Quote the dollar sign
to keep the shell from expanding it. The ordinary linker, `--glibc` mode
and shared TLS consumers accept the option. Leaf TLS providers have
no search path option.

DT_RUNPATH applies only to direct dependencies of the requesting file
and follows LD_LIBRARY_PATH. DT_RPATH precedes LD_LIBRARY_PATH and
extends the search path inherited by children. A child with a RUNPATH
of its own skips that inherited chain on its own requests.
The `--runtime` snapshots still supply the closed group for verification.
The writer never infers search directories from their filenames.
The [path replay](../verification/link_dynamic_path.py) checks the
[search model](dyn-search.md) against glibc's actual link map and PLT
words in fresh namespaces. It also runs a PIE from outside its directory,
checks LD_LIBRARY_PATH precedence and tests a missing indirect library.
The `searchPath` theorem connects the chosen tag to its terminated
string. The [directory proof](../verification/LinkReferenceDynamicPathProofs.lean)
shows how reopening those bytes with a different bias or fallback
name yields the requested directory order and inheritance. Comparisons
check both the tag and the string. Without a path both tags must be absent.

### Dynamic lookup tables

The default `--hash-style=both` emits DT_HASH and DT_GNU_HASH.
Choose `--hash-style=sysv` or `--hash-style=gnu` to emit just one.
The [writer](../verification/LinkReferenceDynamicHash.lean) uses
one bucket per table. The GNU table indexes the exported suffix of
.dynsym. Its bucket is zero when all non-null rows are imports.

The [proof](../verification/LinkReferenceDynamicHashProofs.lean)
recovers exactly the requested tables from the dynamic tags, with the
GNU table preferred when present. For every name the candidates in
each table are precisely the exported rows with that name. The
[replay](../verification/link_dynamic_hash.py) links a caller and its
versioned provider with different styles, checks glibc lookups and
exits, and damages each table independently. It also links, checks and
repairs callers of sectionless GNU-only libraries from GNU ld, LLD,
Bald and Lean, with and without symbol versions. The
[independent count](dyn-hash.md) uses the next lookup table to bound
the complete symbol array even when a chain ends early.

```sh
"$ref" -o gnu-count.so --hash-style=gnu -shared -soname gnu-count.so count.o
python3 verification/link_dynamic_hash.py "$ref" --bald target/debug/bald-elf
```

### Version definitions and imports

[Version tables](../verification/LinkReferenceDynamicVersions.lean)
assign fresh indices to each version definition and each distinct pair
of provider SONAME and version name. `--version NAME` applies to exports
without a suffix. GNU assembler's `.symver` creates explicit aliases.
For example, `.symver previous,op@API_1,remove` and
`.symver current,op@@API_2,remove` export two implementations of op.
The second is the default. Without a script, independent nodes follow
first occurrence in the input symbol table.
The [proofs](../verification/LinkReferenceDynamicVersionProofs.lean)
connect each decoded version entry to its assigned dynamic symbol row.

An ordinary shared object can use a [version script](../verification/LinkReferenceDynamicVersionScript.lean)
in place of `--version`. This example exports count at COUNT_1 and
keeps other definitions private.

```sh
echo 'COUNT_1 { global: count; local: *; };' > count.map
"$ref" -o mapped.so -shared -soname mapped.so --version-script count.map count.o
"$ref" --check mapped.so -shared -soname mapped.so --version-script=count.map count.o
python3 verification/link_dynamic_script.py "$ref" --bald target/debug/bald-elf
```

A map accepts one anonymous block or named blocks with previously
declared parents. [Patterns](../verification/LinkReferenceDynamicVersionPattern.lean)
match whole ELF spellings byte by byte. They accept any number of
`*` and `?` wildcards, bracket sets, ranges, negated sets, escapes and
explicit `extern "C"` blocks. In GNU mode a quoted spelling is literal.
LLD mode interprets wildcard syntax inside quotes and rejects unclosed
classes and reversed ranges. An exact spelling takes priority over
wildcards and a bare star is a fallback. Explicit aliases keep their
versions, which must have a named node. C++ demangling and locale-specific
POSIX character classes remain outside this reader.

The [pattern proof](../verification/LinkReferenceDynamicVersionScriptProofs.lean)
connects selection to the [glob language](../verification/DynScriptGlob.lean).
The [tests](../verification/link_dynamic_patterns.py) compare decoded
exports with GNU ld, LLD and Bald, including spellings containing wildcard
characters. The default GNU mode reverses the parent list on disk
and marks unused empty nodes weak. With `--flavor ld.lld` a node can
have one parent, omitted in the output, and empty nodes remain strong.

The [record proofs](../verification/LinkReferenceDynamicVersionScriptProofs.lean)
recover indices, flags, hashes and all parent names in order from the
mapped Verdef and Verdaux chains. They also establish a decreasing rank
along parent edges. The [replay](../verification/link_dynamic_script.py)
compares both modes with the corresponding system linker and Bald,
checks private binding under preloading, and rejects reordered parents
even when the altered graph is still acyclic.

A trailing `@` with no name defines an unversioned global with a hidden
bit when a version table is present. The writer uses `0x8001` in both
modes, following Bald. A bare link-time import cannot select this row.
The [shared replay](dyn-version.md) also checks that glibc finds the
unversioned definition at run time.

[The alias replay](../verification/link_dynamic_versions.py) uses
`dlvsym` for functions and data, calls both versions from one executable
and checks that a bare reference shares its PLT slot with an explicit
request for the default version. It rejects exchanged version indices
even when both symbols have the same name. A second client uses GCC,
normal C startup and the system C library. GNU ld and Bald link that
client against the Lean-built library. It reads both data versions and
calls both function versions.

R_X86_64_64 references to interposable symbols become .rela.dyn records
with their original addends.
[PLT construction](../verification/LinkReferenceDynamicPlt.lean)
recognizes direct x86-64 calls and tail jumps with R_X86_64_PLT32 and
addend -4 to dynamic functions. Each distinct directly called symbol gets
one lazy stub, GOT word and JUMP_SLOT. The PIE has PT_PHDR, PT_INTERP,
DF_1_PIE and the relocated entry point. In this mode the caller supplies
startup and exit code.

The [GOT writer](../verification/LinkReferenceDynamicFixups.lean) also
accepts RIP-relative 64-bit MOV loads and indirect CALL and JMP from
`-fno-plt` code. It keeps GOTPCREL, GOTPCRELX and REX_GOTPCRELX operands
indirect, with addend -4. The GOTPCREL form of CMPQ with a trailing
imm8 takes addend -5. The checker verifies the immediate and uses
the end of the instruction as the RIP base. All indirect references to
one interposable symbol share one GLOB_DAT word. An ordinary PLT call to the same function uses its
own JUMP_SLOT. The [proofs](../verification/LinkReferenceDynamicGotProofs.lean)
locate the relocation row and show that at any load bias the instruction
addresses the word containing the resolved value after any PLT history.
The test checks the source symbol for each field and compares reads,
writes, indirect calls and tail jumps with GNU ld and Bald, including
versioned imports, regular definitions and preload interposition.

### Read-only pages after relocation

Use `-z relro` to protect the dynamic table, .got, .data.rel.ro,
the initialized TLS template and the startup and shutdown arrays.
Ordinary .data and .bss remain writable. With `-z lazy`, the reserved
three words of .got.plt end at the page boundary and the first deferred
slot begins on the next page. With `-z now`, the entire .got.plt
is protected. The last setting for each option wins independently.
The default is `-z norelro`.

```sh
"$ref" -o sealed -z relro -z now -rpath '$ORIGIN' -pie --dynamic-linker /lib64/ld-linux-x86-64.so.2 start.o libanswer.so
readelf -Wl sealed
python3 verification/link_dynamic_relro.py "$ref" --bald target/debug/bald-elf
```

The [checker](../verification/LinkReferenceDynamicProtection.lean)
locates the page-aligned PT_GNU_RELRO range inside a writable PT_LOAD
using the emitted program headers. The [proofs](../verification/LinkReferenceDynamicProtectionProofs.lean)
relate planned PLT slots to decoded JUMP_SLOT requests and show that
the protected bytes in the [loader model](dyn-lazy.md) are stable after
initial relocation. The [native test](../verification/link_dynamic_relro.py)
checks the actual glibc mappings and observes which slots change on the
first call. It also exercises a protected pointer array spanning two
pages, mutable data, callbacks and dynamic TLS access.

For mixed groups, the [page proof](../verification/DynRuntimeRelro.lean)
also covers dependencies with an unaligned PT_GNU_RELRO start. Glibc
rounds both ends down to a page boundary. Deferred PLT writes must
miss all protected pages, even the bytes before the declared start.
A slot on an incomplete final page can remain writable. The
[resolver tests](../verification/link_dynamic_resolver_pages.py)
compare both boundaries with glibc mappings, without issuing any
native store to a read-only page.

### Binding and proof scope

Use `-z now` to request eager binding.
The writer sets DF_BIND_NOW and DF_1_NOW and preserves DF_1_PIE on
executables. The default, `-z lazy`, leaves those two binding flags
clear. Glibc can still force eager resolution with `LD_BIND_NOW`.
The reader checks the requested mode in `--check`. The PLT comparison
allows different modes when the target addresses agree.

The [loader flags](../verification/LinkReferenceDynamicFlags.lean)
also support `-z origin` (DF_ORIGIN and DF_1_ORIGIN), `-z nodelete`
(DF_1_NODELETE) and `-z nodlopen` (DF_1_NOOPEN). The GNU flavor
omits NODELETE and NOOPEN on PIEs. LLD preserves them. The bit proofs
cover combinations with binding time, DF_SYMBOLIC, static TLS and PIE.
Publication comparison checks both ORIGIN bits independently. The
[namespace replay](dyn-namespace.md) models the restrictions on loading
and unloading. With `--host`, a new NOOPEN plugin or dependency fails
the load check even when the host supplies all referenced symbols.
Path expansion and environment policy stay with the system loader.

The ordinary closed-group replay uses a zero root bias and library
biases spaced 4 GiB apart. Actual load addresses are chosen by glibc.

[The proofs](../verification/LinkReferenceDynamicProofs.lean) distinguish
construction from validation. The shared cell writer establishes all
planned field values on success. Before publishing, the linker also
runs the [dynamic reader](dyn-group.md) on those bytes. The certificate
connects each exported input row to its physical dynamic symbol and
lookup through every emitted hash table. Each contribution is aligned
and its initialized bytes are visible through the decoded load segments
before relocation. For a versioned import the named provider in the
discovered group must define the version. For every planned pointer,
the physical record has its expected ordinal and the word in the
[loader model](dyn-lazy.md) equals the resolved address plus its addend
modulo 2^64 after every call history.

[The binding proofs](../verification/LinkReferenceDynamicBinding.lean)
connect each displacement to its PLT entry at arbitrary bias, decode
the cold and hot paths in the output bytes and associate the physical
JUMP_SLOT with its symbol. The strict group check also requires eager
resolution to succeed in every reachable object. For each decoded
JUMP_SLOT, including those in indirect dependencies, the model gives
the same callee at every call and describes the GOT word before and
after a demand.
The byte preservation proof excludes the four patched bytes per displacement.
`--check` runs the same validation on an existing file. It checks the
reference layout and ignores unused padding. The host loader and the
semantics of the supplied machine code are tested experimentally.

## Compare bindings across layouts

`--compare-data FILE` compares a shared object's initialized writable
contribution with a fresh Lean link after relocation. For example,
using the count library above, run

```sh
ld.bfd -shared -soname libptr.so -o other.so ptr.o libcount.so
"$ref" --compare-data other.so -shared -soname libptr.so ptr.o libcount.so
```

[The reader](../verification/LinkReferenceDynamicData.lean) locates
the contribution using its exported names, sizes, versions and offsets.
It needs at least one data export. The two images share library
snapshots and model biases. Each has its own dynamic symbol order,
relocation tables and load addresses. The [data theorem](../verification/LinkReferenceDynamicDataProofs.lean)
gives equal loaded bytes after any two modeled call histories, because
lazy binding can only patch disjoint jump slots. This describes loader
writes. The program can still modify its own data.
The replay accepts changes to pointer bytes that RELA overwrites and
rejects changes to addends and unrelocated data.

The [captured command check](dyn-proof.md#checking-lean-and-bald-together)
also follows the original Bald arguments, archive groups, provider
selection and Rust retention loop through a fresh Lean link. For each
physical RELA row it identifies the originating input and compares the
loaded pointer in both images, accounting for different data addresses,
symbol slots, version indices and relocation order. Every byte outside
those pointer fields must agree after loading.

`--compare-plt FILE` compares calls in a PIE or shared object with a
fresh Lean link using the same library snapshots. It requires at least
one call. [The reader](../verification/LinkReferenceDynamicLocation.lean)
recovers a PIE caller from the entry point and the input _start offset.
For a shared object it uses one or more exported code symbols. It checks
the interpreter or SONAME, dependency order and caller bytes outside
the displacements. For each call it [follows the encoded branch](../verification/LinkReferenceDynamicCompare.lean)
to the indirect jump, checks the cold GOT word, the pushed relocation
ordinal and the PLT0 resolver addresses, then looks up the decoded import.

[The agreement theorem](../verification/LinkReferenceDynamicAgreement.lean)
gives a common target for each input call under any pair of prior
histories. The caller and PLT instructions are read from executable,
non-writable mappings outside all loader writes. Their bytes stay
unchanged throughout both histories. The files may differ in section
offsets, PLT order and GOT addresses. The comparison covers traditional
x86-64 lazy stubs, including images loaded with eager binding. It makes no equivalence claim for unrelated
data, instructions in the libraries, or the process exit status.
The replay checks actual exit codes separately and redirects one call
to a different valid stub as a negative control.

`--compare-got FILE` covers the GOT operands **and** PLT calls in the
same caller. It requires at least one indirect operand and imported
targets. As with `--compare-plt`, the caller must have the same bytes
and relative placement outside the checked fields. The
[decoder](../verification/LinkReferenceDynamicCompareGot.lean) follows
each displacement to the actual relocation site. A direct call may
go through a traditional lazy stub or a short indirect jump using
the function's GLOB_DAT slot. GNU ld uses the latter when the same
function also has a GOT reference in the fixture.
The [binding theorem](../verification/LinkReferenceDynamicCompareGotProofs.lean)
compares a loaded word with the result of invoking a lazy stub, even
when the files use different mechanisms. Each instruction reaches the
same address after independent call histories. Redirecting the load
to another valid import fails the check.


Callers can also contain local PC32 and PLT32 displacements. The
[checker](../verification/LinkReferenceDynamicCompareLocal.lean) recovers
the target contribution from the caller's own base, exported definitions
or relative pointers in exported objects. It requires one consistent
placement, a valid mapping and the exact signed displacement. For
private .bss it checks the zero-filled extent. The [proof](../verification/LinkReferenceDynamicCompareLocalProofs.lean)
tracks both the local reference and its locating pointer across loader
writes. The [replay](../verification/link_dynamic_relro.py) redirects
either reference or the pointer while keeping all imported calls intact.
Each of those changes fails the comparison.

For eagerly bound TLS callers, [`--compare-tls`](link-tls.md#comparing-dynamic-tls)
also accepts reordered functions and the x86-64 GD and descriptor
relaxations to initial-exec.

For ordinary PIEs and DSOs, [`--compare-unwind FILE`](link-unwind.md#comparing-dynamic-unwind-tables)
compares the CFA rules and lookup ranges at their respective text
addresses. Supply `--against` to use a different set of providers
for the candidate.

### Independent library layouts

`--compare-code FILE` takes a complete second set of libraries after
`--against`. Each side gets its own [loader group](../verification/LinkReferenceDynamicIndependent.lean).
Both groups must have the same reachable SONAMEs and ordered DT_NEEDED
edges. The snapshot order, file offsets, dynamic symbol indices and
modeled load biases may differ. To compare the answer example above
with an executable and provider both linked by GNU ld, run

```sh
mkdir -p gnu
echo 'ANSWER_1 { global: answer; };' > answer.map
ld.bfd -shared -soname libanswer.so --version-script answer.map -o gnu/libanswer.so answer.o
ld.bfd --enable-new-dtags -rpath '$ORIGIN' -pie --dynamic-linker /lib64/ld-linux-x86-64.so.2 -o gnu/app start.o gnu/libanswer.so
"$ref" --compare-code gnu/app -rpath '$ORIGIN' -pie --dynamic-linker /lib64/ld-linux-x86-64.so.2 start.o libanswer.so --against gnu/libanswer.so
python3 verification/link_dynamic_code.py "$ref" --bald target/debug/bald-elf
```

The [checker](../verification/LinkReferenceDynamicCompareCode.lean) follows
all imported PLT and GOT operands of the caller to sized function
definitions. It checks the winning provider, name, version, default
status, visibility, binding and all bytes within the declared function
extent. The [proof](../verification/LinkReferenceDynamicCompareCodeProofs.lean)
recovers those bytes at each actual target minus its provider's bias
after arbitrary caller and provider binding histories.

This comparison requires executable, non-writable, relocation-free
target bytes. It suits small leaf functions. Equal bytes alone give
no guarantee about data read by those instructions or their result.
The [replay](../verification/link_dynamic_code.py) separately executes
the PIE and shared callers in lazy, eager and uncached modes and checks
that every pair returns 42.

### Joint publication of code and data

`--compare-publication FILE` checks an ordinary shared object or
freestanding PIE against a fresh link of the same inputs. Use
`--against` for a separately linked set of libraries. As with
`--compare-scope`, both sides must discover the same ordered graph.
Each side can place its providers, symbols and relocation slots
independently. Use the same hash, binding and protection options as
the link being checked. With the freestanding inputs above, run

```sh
target/debug/bald-elf --flavor ld.bfd --hash-style=both -z relro -rpath '$ORIGIN' -pie --dynamic-linker /lib64/ld-linux-x86-64.so.2 start.o libanswer.so -o bald-app
"$ref" --compare-publication bald-app --hash-style=both -z relro -rpath '$ORIGIN' -pie --dynamic-linker /lib64/ld-linux-x86-64.so.2 start.o libanswer.so
python3 verification/link_dynamic_program.py "$ref" --bald target/debug/bald-elf
```

The [symbol checker](../verification/LinkReferenceDynamicProgramSymbols.lean)
maps each planned row to a distinct physical slot by definition status,
name and version, including multiple versions of one spelling. It checks
the binding, type, size, visibility, version provider and version classes.
GNU absolute version labels are allowed only for declared versions with
the expected attributes. Every table must find each user export.

The [input reader](../verification/LinkReferenceDynamicProgramInputs.lean)
follows each call, indirect operand and data pointer to a physical site.
An eager GOT word can serve both an indirect call and a short PLT stub.
The pointer cases include local RELA and RELR addresses. All decoded
relocations must be accounted for, even when several inputs share a
slot. The [proofs](../verification/LinkReferenceDynamicProgramProofs.lean)
relate the actual reads or dispatches to the same input occurrence after
independent histories. Each symbolic use has the same winning identity
and addend, or the same unresolved weak result. Each local pointer
names the same contribution and offset. All remaining literal bytes
in the input code and data agree, including zeros in BSS.

The [checker](../verification/LinkReferenceDynamicProgram.lean)
also checks hash style, binding time, the GNU_RELRO pages and any
supported input unwind frames. It requires an entry or public definitions
to locate the text and at least one public label per data contribution.
Keep the same instruction encodings outside the checked displacements.
COPY and IFUNC use the mixed publication checks below. For a
comparison of calls that execute different instructions see
[exit status](#exit-status-from-bound-calls).

The replay links the four members of a dependency diamond, including
a PIC C callee, and executes the results with glibc. It changes a version
at a call, redirects a GOT load and swaps pointer targets while keeping
the set of runtime lookups intact. All three changes fail publication.

For a provider-first list of Bald commands, the
[captured graph check](dyn-proof.md#checking-a-graph-of-code-and-data-publications)
also verifies the input archive selections and the translated retention
loop. Each physical site is traced back to an original SHT_RELA entry
in a selected object or archive member.

### Joint publication with COPY and IFUNC

The same `--compare-publication FILE` command also accepts mixed x86-64
images. It links the original inputs afresh, reads each group separately
and executes all eager resolvers in dependency order. Each lazy IFUNC
then receives two requests. The [proofs](../verification/LinkReferenceDynamicPublicationPairProofs.lean)
connect the machine return to the installed word and show that the
second demand reads the cache without changing the session.
`--max-steps N` immediately after the filename changes the default limit
of 4096 instructions per resolver or implementation.

The [input checks](../verification/LinkReferenceDynamicPublicationUses.lean)
follow actual displacements to PLT entries, GOT slots, local IFUNC stubs
and COPY destinations. They require the provider's section alignment at
the source symbol's offset. A page-aligned address in one layout alone
doesn't impose page alignment in the other. Each COPY name and alias
must select the right storage in both lookup directions. The entire
destination equals the relocated source even after lazy demands. The
[comparison](../verification/LinkReferenceDynamicPublicationPair.lean)
keeps literal bytes intact and uses logical addresses for complete
relocated pointer fields, including self-pointers.

The comparison requires section tables consistent with the load mappings,
corresponding positions within input text and data, matching GNU
properties, and matching resolver and implementation locations. It
checks straight-line implementation bytes through RET. A change between
an implementation address and a canonical PLT address is observable.
The C entry variant uses the reference startup stub. System ABI imports
stay external. These checks cover publication and binding, without
claiming arbitrary application execution or equivalence of private
resolver side effects.

The [glibc replay](../verification/link_dynamic_mixed_publication.py)
links the same bodies with Lean, GNU ld, LLD and Bald. It exercises
eager and lazy calls, versioned storage, reverse alias binding,
relocated self-pointers, an IFUNC and a COPY in one executable, and
a replacement library whose implementation changes with no name change.

```sh
python3 verification/link_dynamic_mixed_publication.py "$ref" --bald target/debug/bald-elf
```

### Pointer tables across layouts

Use `--compare-pointers` for shared objects whose corresponding pointers
can have different numeric values. To try this with the count library
and pointer object above, build the second provider in a new directory.

```sh
mkdir -p ptr-alt
echo 'COUNT_1 { global: count; };' > ptr-alt/count.map
ld.bfd -shared -soname libcount.so --version-script ptr-alt/count.map -o ptr-alt/libcount.so count.o
ld.bfd -shared -soname libptr.so -o ptr-alt/libptr.so ptr.o ptr-alt/libcount.so
"$ref" --compare-pointers ptr-alt/libptr.so -shared -soname libptr.so ptr.o libcount.so --against ptr-alt/libcount.so
python3 verification/link_dynamic_pointers.py "$ref" --bald target/debug/bald-elf
```

The [reader](../verification/LinkReferenceDynamicComparePointers.lean)
checks the graph and bindings as in `--compare-scope`. Supply each
alternative dependency after `--against`. Omit that list when the
library has no dependencies. At least one pointer must appear in .data
or .data.rel.ro. Every such contribution and each target contribution
of a local pointer must have an export that fixes its placement.
Local addends must fall inside the target contribution.

The [proof](../verification/LinkReferenceDynamicComparePointersProofs.lean)
identifies each RELA or RELR pointer by its target contribution and
offset. Each symbolic pointer must select the same provider and version
with the same addend at the same field. An unresolved weak symbol
contributes zero. All remaining bytes in the compared contributions
match and remain outside loader writes. These guarantees hold after
independent histories of lazy binding, before program writes. They
cover the pointers themselves and do not establish equality of the
objects or functions reached through them.

The [replay](../verification/link_dynamic_pointers.py) checks all four
linkers. It exchanges two versions of the same symbol without changing
the set of lookups. It also substitutes an integer that equals a pointer
at bias zero. Both changes fail the comparison.

### Exit status from bound calls

For the freestanding example, check that both entries call the same
providers in the same order and exit with status 42.

```sh
"$ref" --compare-exit gnu/app 42 -rpath '$ORIGIN' -pie --dynamic-linker /lib64/ld-linux-x86-64.so.2 start.o libanswer.so --against gnu/libanswer.so
python3 verification/link_dynamic_exit.py "$ref" --bald target/debug/bald-elf
```

The [execution checker](../verification/LinkReferenceDynamicChainRun.lean)
runs the loader's startup callbacks and then enters each executable with
unknown registers. Each layout uses its
own instructions and call displacements. The [decoder](../verification/LinkReferenceDynamicChain.lean)
follows the root's input operands and the nested callees' PLT and GOT
instructions to the winning definitions. A near PLT branch must reach a
checked stub, including its cold resolver path for a JUMP_SLOT. Each
callee needs a public, sized function in executable, non-writable storage.

The [interpreter](../verification/LinkReferenceDynamicChainStep.lean)
uses the [x86-64 model](../verification/DynMachine.lean) for integer
operations and branches. Calls pass up to six integer or object pointer
arguments and return a scalar in RAX. It supports nested and tail calls,
private stack alignment space and integer reads and writes through
GOT pointers to sized objects. [Memory operands](../verification/LinkReferenceDynamicChainOperand.lean)
can transfer one, two, four or eight bytes and update a field in place.
An object pointer can pass through a register or a call and pick up a
nonnegative displacement. Unknown operands, system calls other than
exit and exit_group, and unsupported instructions fail the check.

For a freestanding PIE, [startup](../verification/LinkReferenceDynamicChainStartupOrder.lean)
runs the executable's DT_PREINIT_ARRAY first. It follows glibc's default
depth-first ordering from the end of the breadth-first scope. Each
dependency runs DT_INIT followed by DT_INIT_ARRAY in ascending slot
order. A cycle with library initializers fails the check. The executable's
own DT_INIT and DT_INIT_ARRAY belong to libc startup and a raw exit
syscall skips finalizers. The checker requires callbacks to return,
including after a tail call, and permits a void return.

The [slot proof](../verification/LinkReferenceDynamicChainStartupWords.lean)
uses the actual relocated word at every preinit and init array index.
That word survives any earlier lazy calls and approved application
writes. The [target check](../verification/LinkReferenceDynamicChainStartup.lean)
locates the executable destination even when a versioned symbol
selects a different library. Local callbacks need a file-backed code
section. A sized public function can also use its dynamic symbol.
Trace events identify the owning slot, provider, visible aliases and
return to the loader. Hidden callbacks are compared by those observations
and their execution effects. The check does not require identical code.

The [memory model](../verification/LinkReferenceDynamicChainMemory.lean)
keeps each read and write inside a mapped object, away from dynamic
relocations. Writes also require readable, writable, non-executable
storage outside RELRO, the dynamic directory and the reserved GOT.
Each byte is recorded at its address in this layout. Its trace entry
lists every public object name, version and offset that covers it.
Later reads use the last write, even across calls, partial stores and
overlapping aliases. Unwritten bytes still come from the loaded image.

Each execution has a default limit of 1,024 steps across the whole
group. Each instruction and each callback dispatch costs one step. Immediately after the exit status, pass `--max-steps N`
for an explicit limit or `--until-exit` to search without a fixed
cutoff. The latter doubles the budget only after exhaustion. Use a
finite budget for a program that may loop forever. The two layouts can
take different numbers of steps.

Each run keeps one catalogue of object names and extents, with a proof
that it matches the loaded files. To keep long loops practical, the
interpreter periodically tabulates the sixteen register values. The
`refresh_eq` proof preserves the entire CPU state, including unknown
inputs, flags, pointers and earlier memory writes.

`duration` and `terminating` in the
[execution proofs](../verification/LinkReferenceDynamicChainProofs.lean)
relate the evaluator in both directions to a terminating run with no
fuel parameter. All sufficient budgets return the same trace and
status. `searchComplete` proves that if two terminating runs agree on
the required observations, each earlier attempt reports exhaustion
and the first sufficient attempt produces their certificate.

The [proof](../verification/LinkReferenceDynamicChainProofs.lean)
replaces each instruction fetch, dispatch, GOT word and scalar read by
the actual loaded observation after arbitrary binding histories. The
two executions have the same nonempty call trace, including selected
owners and versions, object fields and values read or written, full
integer returns and the requested low byte of the Linux exit or exit_group
argument. The [effects proof](../verification/LinkReferenceDynamicChainEffects.lean)
`stateAgreement` gives final states with equal last writes for every
named byte. `observed` identifies that byte in each modified memory.
This comparison includes overwritten stores. On a trace mismatch,
the checker reports the first differing event, counting from one.
The [prefix proof](../verification/LinkReferenceDynamicChainDifference.lean)
establishes that all earlier events agree. A changed write can differ
in value or in the aliases that cover its bytes. The comparison makes
no claim about unobserved initial values.
Use `--compare-code` for literal equality of the entire selected functions.

The [handoff proof](../verification/LinkReferenceDynamicChainHandoff.lean)
splits a terminating run at the actual ELF entry. Registers and private
frames start afresh. The heap retains every constructor store.
[`startupAgreement`](../verification/LinkReferenceDynamicChainStartupProofs.lean)
gives equality of the last write to every named byte at that point,
even if the application overwrites it later. The
[startup replay](../verification/link_dynamic_startup.py) checks the
callback schedule against glibc with GNU ld, LLD, Bald and Lean. It
also swaps two exported no-op callbacks and inserts a dead write.
Both variants still exit 42 and fail trace agreement.

The [integration replay](../verification/link_dynamic_integration.py)
links an archive member defining an inline C++ variable and a second
object with the same COMDAT group. A version script exports the selected
definition. An initializer reads it and adds the value to COMMON storage.
Another initializer calls across a DSO boundary to add 27. The replay
checks first-load refusal under NOOPEN, startup reuse, a versioned lookup
and publication across GNU, LLD, Bald and Lean layouts. Changing the
initializer from 15 to 271 preserves the exit byte and passes publication.
The execution comparison reports the first different load at event 2.

The [leaf](../verification/link_dynamic_exit.py) and
[nested](../verification/link_dynamic_chain.py) replays run all four
linkers under lazy, eager and uncached binding. Changing the inner
function from 42 to 43 preserves scope agreement and fails execution
agreement. Returning 298 instead preserves even the process exit status.
A wrapper also passes a pointer to an imported array and an integer
argument to independently compiled GCC and Clang callees. A separate
load and addition can agree with a single memory-source addition.
Reading a different field with the same value still fails.

The [write replay](../verification/link_dynamic_writes.py) updates an
array in a callee and reads the result through a different name in
the caller. It covers zero-filled storage and overlapping stores.
Moving an alias while preserving every scalar result fails comparison.
Two loops update a shared word 258 times. Only one exhausts the initial
budget. Retrying from the initial memory recovers identical effects and
a full result of 298, which gives exit status 42.

```sh
python3 verification/link_dynamic_chain.py "$ref" --bald target/debug/bald-elf
python3 verification/link_dynamic_writes.py "$ref" --bald target/debug/bald-elf
```

### Transitive symbol bindings

`--compare-scope FILE` uses the same `--against` syntax and checks each
symbol relocation throughout the reachable graph. The [comparison](../verification/LinkReferenceDynamicCompareScope.lean)
includes the requesting SONAME, the reference and selected definition
with their names, versions, binding and visibility, and any absolute
pointer addend. An unresolved weak request has a distinct outcome.
Multiple identical lookups can share one slot, and GLOB_DAT and
JUMP_SLOT may implement the same lookup in different layouts.

The [theorem](../verification/LinkReferenceDynamicCompareScopeProofs.lean)
gives a matching site in each direction. For any prior call history,
the word in memory or the result of PLT dispatch is the corresponding
layout's selected address plus the addend modulo 2^64. A missing weak
symbol contributes zero. Relative relocations have no symbol lookup.
This comparison alone makes no claim about implementation bytes.

```sh
"$ref" --compare-scope gnu/app -rpath '$ORIGIN' -pie --dynamic-linker /lib64/ld-linux-x86-64.so.2 start.o libanswer.so --against gnu/libanswer.so
python3 verification/link_dynamic_scope.py "$ref" --bald target/debug/bald-elf
```

The [diamond replay](../verification/link_dynamic_scope.py) rebuilds
the executable, both wrappers and their common versioned library with
each linker. It changes an internal lookup or pointer addend while
keeping the same root and ordered dependency graph. Four of the five
rejected alternatives still return 42 in all three glibc binding modes.
