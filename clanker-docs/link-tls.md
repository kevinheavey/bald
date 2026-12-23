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
## Access models

[System links](system-link.md) take thread-local variables in programs and libraries from any object. Code reaches a
variable in one of these ways, and the linker keeps the instructions that the compiler chose:

| Model | Relocations in the object | Words that the loader fills in |
| --- | --- | --- |
| General-dynamic (GD) | `TLSGD`, then a call by `PLT32`, `GOTPCREL` or `GOTPCRELX` | Module number and offset, for `__tls_get_addr` |
| Local-dynamic (LD) | `TLSLD` with the same call, then `DTPOFF32` for each variable | Module number of the file itself |
| Descriptor (GNU2) | `GOTPC32_TLSDESC`, then `TLSDESC_CALL` | A function and its argument |
| Initial-exec (IE) | `GOTTPOFF` | Distance from the thread pointer |
| Local-exec (LE) | `TPOFF32`, `TPOFF64` | None |

- The two words of GD and of a descriptor stand together. All accesses of one model to one variable can share them.
- A GOT word that one function calls through (`-fno-plt`) and a PLT call can both lead to `__tls_get_addr`. This
  function is `GLIBC_2.3` of the loader `ld-linux-x86-64.so.2`, which therefore has to be part of the link.
- A shared object with IE sets `DF_STATIC_TLS`. It can only be opened later if glibc has room left in the static block.
- For a variable that no other module can bind, the relocations have no symbol. The second word of GD already holds
  the offset, and `DTPOFF32` can have an addend that leads outside of the variable. `_TLS_MODULE_BASE_` is the
  descriptor of the start of the block, for LD in the GNU2 style. It takes no storage and is not exported.
- The thread pointer is behind the program's block, so distances are negative.
- An archive member or object that says a name is thread-local, next to one that says it is not, is an error.

Other linkers rewrite accesses if they know more than the compiler did. `LinkReferenceCompare`
[accepts these](system-link.md#comparing-other-linkers), and
[`SystemLinkTlsForms`](../verification/SystemLinkTlsForms.lean) proves that each computes the same address:

| From | To |
| --- | --- |
| GD for a variable of the program | Load the thread pointer from `%fs:0`, add the offset with `lea` |
| GD for a variable of a library | Load the thread pointer, add the offset from a GOT word |
| LD in a program | Load the thread pointer, with padding. `DTPOFF32` fields become distances from it |
| Descriptor | `mov` of the offset, or a load from a GOT word, and a two-byte `nop` |

For LD, one linker subtracts the size of the block when it computes the base, and another does so in each `DTPOFF32`
field. All fields of a file have to go with its base.

GNU ld can put descriptors into the relocations of the PLT, for loaders that fill them in at the first use. It then adds
a piece of code that `DT_TLSDESC_PLT` and `DT_TLSDESC_GOT` name. [This code](system-link.md#in-memory) must pass on the
descriptor, change no register, and use words that nothing else uses.

## Dynamic providers

A shared object that exports thread-local variables:

```sh
export LEAN_PATH=$(mktemp -d)
(cd verification && python3 ../scripts/compile-lean.py --deps --exe LinkReferenceLinker --exe LinkReferenceCompare \
    --exe SystemLinkThreadMain --exe SystemLinkRunMain SystemLinkTlsCompareProofs)
ref="$LEAN_PATH/LinkReferenceLinker"
echo '__thread int x = 42;' | gcc -O2 -fPIC -x c -c -o vars.o -
"$ref" -o vars.so -shared -soname vars.so vars.o
ld.bfd -shared -soname vars.so -o other.so vars.o
"$LEAN_PATH/LinkReferenceCompare" other.so -shared -soname vars.so vars.o
"$LEAN_PATH/SystemLinkRunMain" supply other.so -shared -soname vars.so vars.o
```

A symbol holds the offset in the template, not an address. The zero-filled end takes no room in the file. The last
command compares the variables [without any program that uses them](system-link.md#in-memory).

[The test](../verification/link_dynamic_tls.py) opens such libraries when two threads already run, and checks initial
values, alignment and that each thread has storage of its own. It also has a library that uses another one with a
variable of the same name, and damages sizes, offsets, versions and the template.

## Dynamic consumers

```sh
loader=/lib64/ld-linux-x86-64.so.2
echo 'extern __thread int x; int read_x(void) { return x; }' | gcc -O2 -fPIC -x c -c -o read.o -
"$ref" -o read.so -shared -soname read.so read.o vars.so $loader
LD_LIBRARY_PATH=. python3 -c 'import ctypes; print(ctypes.CDLL("./read.so").read_x())'
```

The loader is on the command line because it defines `__tls_get_addr@GLIBC_2.3`. Compiler drivers pass it too. An
executable or library that defines the same name first wins the search, as for any other symbol. Each definition keeps
its own storage.

These tests link such libraries with the Lean linker, GNU ld and Bald. They run them in several threads and damage the
code, the relocations or the objects:

| Test | What it covers |
| --- | --- |
| [link_dynamic_tls_use.py](../verification/link_dynamic_tls_use.py) | GD, IE and descriptors, and assembly functions without a size |
| [link_dynamic_tls_indirect.py](../verification/link_dynamic_tls_indirect.py) | Calls of `__tls_get_addr` through the GOT, alone and next to PLT calls |
| [link_dynamic_tls_objects.py](../verification/link_dynamic_tls_objects.py) | Several objects with constructors, unwind records and packed relocations |
| [link_dynamic_tls_public.py](../verification/link_dynamic_tls_public.py) | A library that uses its own exports, which an earlier library can replace |
| [link_dynamic_tls_compare.py](../verification/link_dynamic_tls_compare.py) | Combinations of models in all linkers' files, with and without CET. Access of another variable, wrong registers and changed provider order |
| [link_dynamic_tls_properties.py](../verification/link_dynamic_tls_properties.py) | [GNU properties](#gnu-properties-and-protected-tls-calls) |
| [dyn_tls.py](dyn-tls.md#native-replay) | The words that glibc writes, in the model of static blocks |
| [dyn_dtv.py](dyn-dtv.md#lean-linked-instruction-fields) | Blocks that glibc makes at the first use, and module numbers that are used again |

### Comparing dynamic TLS

Use the linker arguments, in the same order:

```sh
target/debug/bald-elf -o other.so -z now -shared -soname read.so read.o vars.so $loader
"$LEAN_PATH/LinkReferenceCompare" other.so -z now -shared -soname read.so read.o vars.so $loader
"$LEAN_PATH/SystemLinkThreadMain" other.so --with=vars.so --against=vars.so -z now -shared -soname read.so read.o vars.so $loader
```

The first checks the instructions, the words and what they ask for. The second also
[follows the search](#library-search) through the libraries.

### GNU properties and protected TLS calls

The notes in `.note.gnu.property` say what [each object](link-reference.md#gnu-x86-properties) was built for. Merging
follows GNU ld:

- `FEATURE_1_AND`, for indirect branch tracking (IBT) and shadow stacks, has the bits that all files have. One
  unmarked object clears them.
- `NEEDED` words have the bits of any file. `USED` words too, but only if every file has the note.
- The largest stack request counts, and a request for zero is still a request. One file is enough for
  `NO_COPY_ON_PROTECTED`.
- The notes of selected files count even if `--gc-sections` removes all their code. Archive members that are not
  extracted don't count.

Whether the startup files carry the notes depends on the distribution, so
[the test](../verification/link_dynamic_tls_properties.py) adds an unmarked object to its programs.

With IBT, a call goes to an entry in `.plt.sec` that starts with `endbr64`, and a slot that is not bound leads to
another `endbr64` in `.plt`. GNU ld and Bald describe [both parts to the unwinder](link-unwind.md#split-plt-frames).
The test runs programs and C++ exceptions with these files. It does not need a processor that enforces CET.

## Public TLS in a shared library

A library can define a variable, export it and use it in its own code:

```sh
echo '__thread int answer = 42; int *address(void) { return &answer; }' | gcc -O2 -fPIC -x c -c -o own.o -
"$ref" -o own.so -shared -soname own.so own.o $loader
```

The relocations still name the variable, so an earlier module can replace it. Local-dynamic code always uses the
library's own block.

## Importing TLS and functions together

A program with glibc can use the variables and functions of `own.so`:

```sh
mkdir -p bin && ln -sf "$ref" bin/ld
echo 'extern __thread int answer; extern int *address(void);
int main(void) { return address() == &answer ? answer : 1; }' | gcc -O2 -fPIE -x c -c -o client.o -
gcc -Bbin/ -pie -Wl,-rpath,'$ORIGIN' -o client client.o own.so
./client || test "$?" = 42
```

A library's constructors run once, in the thread that loads it. Threads that start later get the initial values
from the file, not the constructor's.

| Test | What it covers |
| --- | --- |
| [link_dynamic_tls_library.py](../verification/link_dynamic_tls_library.py) | Variables, functions and constructors of one library, and GNU ld's code for late descriptors |
| [link_dynamic_tls_mixed.py](../verification/link_dynamic_tls_mixed.py) | Ordinary libraries before or after one with variables, copied data and functions of further libraries |
| [link_dynamic_tls_scope.py](../verification/link_dynamic_tls_scope.py) | Libraries of all linkers with competing definitions. A library that returns the same value but comes from elsewhere |
| [link_dynamic_provider_calls.py](../verification/link_dynamic_provider_calls.py) | The order of calls in a library's constructor, also in one that only another library needs |
| [link_dynamic_tls_callbacks.py](../verification/link_dynamic_tls_callbacks.py) | Order and identity of constructors, from two libraries or replaced by another |
| [link_dynamic_tls_owner.py](../verification/link_dynamic_tls_owner.py) | Constructors that write to private variables, in files without symbols |

### Library search

[`LinkReferenceDynamicTlsScope`](../verification/LinkReferenceDynamicTlsScope.lean) follows the search for any
program: the libraries breadth first by DT_NEEDED, their hash tables and versions.
[Its theorems](../verification/LinkReferenceDynamicTlsScopeProofs.lean) connect the chosen definition with the tables
of the files, and give the bytes of copied variables.
[`TlsCrt`](../verification/LinkReferenceDynamicTlsCrtProofs.lean) does so for the functions that run at startup and
exit. [`SystemLinkTlsScope`](../verification/SystemLinkTlsScope.lean) applies both to a planned program.

## Local-dynamic access

```sh
echo 'static __thread int n = 41; int next(void) { return ++n; }' |
  gcc -O2 -fPIC -ftls-model=local-dynamic -x c -c -o local.o -
"$ref" -o local.so -shared -soname local.so local.o $loader
python3 -c 'import ctypes; print(ctypes.CDLL("./local.so").next())'
```

Private variables do not appear in the dynamic symbol table, even if another object of the library uses them.

| Test | What it covers |
| --- | --- |
| [link_dynamic_tls_local.py](../verification/link_dynamic_tls_local.py) | Three libraries with equal private names in running threads, and a negative addend |
| [link_dynamic_tls_private.py](../verification/link_dynamic_tls_private.py) | All models across four objects. Compares the words that glibc writes while an earlier library has the same names |
| [link_dynamic_tls_static.py](../verification/link_dynamic_tls_static.py) | Private IE words and descriptors, also in a library with nothing but private zero-filled storage |

## Glibc startup

```sh
echo 'static __thread volatile int x=40; int main(int argc, char **argv) { return x+argc; }' |
    gcc -O2 -fPIE -x c -c -o main.o -
gcc -Bbin/ -pie -o app main.o
./app argument || test "$?" = 42
```

The loader sets `%fs` and makes the blocks for the main thread. `pthread_create` does so for the others. The program's
startup files pass `main` to `__libc_start_main@GLIBC_2.34`.

These tests build programs with the Lean linker, GNU ld and Bald. Each runs with late, immediate and repeated binding,
and has damaged copies that the comparison must refuse:

| Test | What it covers |
| --- | --- |
| [link_libc.py](../verification/link_libc.py) | Arguments, environment, output, threads, backtraces, and local-exec offsets of both widths |
| [link_libc_tls_objects.py](../verification/link_libc_tls_objects.py) | Variables of several objects used from constructors, `main` and a thread. Initial-exec offsets that need no relocation |
| [link_libc_tls_relax.py](../verification/link_libc_tls_relax.py) | GD, LD and descriptors for variables of the program, next to imported ones |
| [link_libc_tls_compare.py](../verification/link_libc_tls_compare.py) | Rewritten accesses and templates of other linkers, also without section headers |
| [link_libc_gc.py](../verification/link_libc_gc.py) | [Collected](link-unwind.md#collecting-a-glibc-pie-or-runtime-library) variables and imports of dead code |

### Split startup calls

An object can add calls to the functions `_init` and `_fini`, with instructions in `.init` and `.fini`. `crti.o` and
`crtn.o` hold the start and end of both. `_init` runs between `.preinit_array` and `.init_array`, and `_fini` after
`.fini_array`. All pieces must follow each other in input order. [The test](../verification/link_libc_routines.py)
exchanges, removes and damages such calls, with and without collection. It also throws and catches a C++ exception
before `main`.

### Comparing startup callbacks

GCC's startup files add functions of their own: a call of `__gmon_start__` in `.init`, `frame_dummy` in `.init_array`,
and the call of `__cxa_finalize` in `.fini_array`. Their weak names can stay undefined.
[The comparison](system-link.md#comparing-other-linkers) treats them like all other inputs.
[The test](../verification/link_libc_callbacks.py) exchanges, repeats and removes entries of all three arrays, and
lets `LD_PRELOAD` replace a constructor.

### Stack guards and fortified calls

glibc's stack guard is at `%fs:0x28`, in the thread control block and not in the program's own variables.
`__stack_chk_fail` has version `GLIBC_2.4`, and the checked functions such as `__memcpy_chk` have `GLIBC_2.3.4`.
[The test](../verification/link_libc_guard.py) uses
`-fstack-protector-strong -D_FORTIFY_SOURCE=3 -fcf-protection=full` in threads, a library and a C++ cleanup. It
changes the guard's address and the version of a call.

## Rust threads and TLS destruction

Generated code for `thread::spawn` reads a variable of the shared `libstd` for the smallest stack size. This is an
ordinary import through the GOT. [The test](../verification/link_libc_rust_thread.py) runs
[a program](../verification/link_libc_rust_thread.rs) with `thread::spawn` and `thread::scope`. In each pair, one
thread returns and one panics. The program checks the panic's value and that each thread's destructors have run.

## C++ TLS initialization and destruction

GCC and Clang register the destructor of a `thread_local` with `__cxa_thread_atexit@CXXABI_1.3.7`, and that of a
global with `__cxa_atexit@GLIBC_2.2.5`. Both take the address of `__dso_handle`, a private word of `crtbeginS.o` that
points to itself. It must not be exported, and all registrations of a file must use the same one.

[The test](../verification/link_libc_lifetime.py) lets the first construction fail and the next one succeed. It checks
that three threads and the main thread destroy their objects in reverse order, before the global. It changes the
pointers and the address in a registration.

### Retrying a shared local static

A `static` in a function uses `__cxa_guard_acquire`, `__cxa_guard_abort` and `__cxa_guard_release` of `CXXABI_1.3`.
The last two have the same signature and version, so only their names tell them apart. GCC 14 calls
`__cxa_call_terminate@CXXABI_1.3.15` if a `noexcept` destructor throws. [The test](../verification/link_libc_once.py)
lets a constructor throw in one thread and succeed in another, and exchanges the slots of both functions.

## TLS imports at process startup

```sh
echo '__thread int shared = 37;' | gcc -O2 -fPIC -x c -c -o shared.o -
echo 'extern __thread int shared; int main(void) { return shared+5; }' | gcc -O2 -fPIC -x c -c -o read-main.o -
"$ref" -o state.so -shared -soname state.so shared.o
gcc -Bbin/ -pie -Wl,-rpath,'$ORIGIN' -o read-main read-main.o state.so
./read-main || test "$?" = 42
```

[One test](../verification/link_libc_tls_imports.py) uses all models for two libraries and the program's own
variables, from constructors, `main` and a thread. [Another](../verification/link_libc_tls_providers.py) also takes
the libraries from different linkers. It redirects accesses to another library and changes one whose definition is at
the same offset.

## Exceptions with imported TLS

Destructors, `Drop` and handlers can use the variables of a library while the unwinder runs.

Clang can choose a type for a handler with `cmove` or `cmovne` from the GOT. Such a load must keep its condition and
must not become a `lea`. The processor reads the source even if the condition is false, but the register then keeps
its value.

| Test | What it covers |
| --- | --- |
| [link_libc_tls_unwind.py](../verification/link_libc_tls_unwind.py) | A C++ destructor and a Rust `Drop` that count in a library's variables, on two threads. Relocations moved onto unwind records, tables and class descriptors |
| [link_libc_tls_pointer.py](../verification/link_libc_tls_pointer.py) | A thrown pointer to a library's variable, a thrown `nullptr` and conditional moves |

## The same results without a profile

The older linker proved its theorems about thread-local variables for models that listed every section and symbol of
an image. It has been deleted, and these theorems with it. The following modules prove them for any planned
`SystemLink.Image` on x86-64, and for any file that [compares equal](system-link.md#comparing-other-linkers) to one:

- [`SystemLinkScanProofs`](../verification/SystemLinkScanProofs.lean): each relocation has the entries that it needs,
  so `Linked` holds for every finished file (`linked`).
- [`SystemLinkTls`](../verification/SystemLinkTls.lean): an entry finds the address of its variable in any thread
  (`entry_reaches`). `Modules` has what the loader decides, namely module numbers and the place of each block.
- [`SystemLinkTlsAccess`](../verification/SystemLinkTlsAccess.lean) and
  [`SystemLinkTlsLocal`](../verification/SystemLinkTlsLocal.lean): the same for the code of our own files, by each
  access model (`access_reaches`, `local_reaches`, `exec_reaches`), and for calls, exports and initial values.
- [`SystemLinkTlsForms`](../verification/SystemLinkTlsForms.lean): running rewritten code gives the same address.
- [`SystemLinkCompareThread`](../verification/SystemLinkCompareThread.lean) and
  [`SystemLinkTlsCompareProofs`](../verification/SystemLinkTlsCompareProofs.lean): each access that a comparison
  follows in another linker's file finds its variable (`found_finds`), and two such files use the same one
  (`equivalent`).
- [`SystemLinkTlsScope`](../verification/SystemLinkTlsScope.lean): a plan as input to the check of the
  [library search](#library-search), which takes any program.

They assume that the loader keeps to `Modules.Answers`: the search finds what the hash tables say, and
`__tls_get_addr` and the descriptor resolvers return what glibc's do. A weak variable that is absent from the link has
no address, so `equivalent` leaves it out.


`SystemLinkThreadMain FILE [--with=LIBRARY]... [--against=LIBRARY]... ARGUMENT...` follows the accesses and the
library search of another linker's file and of our own link of the same command. `--with=` names our libraries,
`--against=` those of the other file. Libraries that are not named belong to the system, and it assumes that they
supply what the others need. [The test](../verification/system_link_threads.py) uses files from GNU ld, LLD and Bald.

This table has each theorem that depended on such a model and was deleted with the older linker. The modules' names
start with `LinkReferenceDynamic`. Those on exceptions are in
[the roadmap](lean-linker-roadmap.md#stream-111-unwinding-proofs).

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
| `TlsCrtProofs`, `TlsScopeProofs`: all | The same names, still in these modules. They take any `Dependencies.Program` |

`sameTemplate` said that both files have equal templates. Linkers can place the sections of one in different orders, so
`same_start` says it for each input section at its own place.
