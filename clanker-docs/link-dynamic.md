# Dynamic ELF output from Lean

[System links](system-link.md) describe the linker, what a successful link means and how files of other
linkers are compared. This document has the details of dynamic x86-64 output: the rules of glibc, GNU ld and
LLD that it follows, the tests that cover them, and what the
[theorems of the `LinkReferenceDynamic*` modules](#what-the-remaining-modules-prove) say.
[Thread-local variables](link-tls.md) and [unwinding](link-unwind.md) have documents of their own.

These modules come from an older linker, which had a model of its own for each kind of image. It is deleted. The
modules that stayed hold for any program, or planned links use them.
[The roadmap](lean-linker-roadmap.md#stream-108-the-older-dynamic-linker) and
[the thread-local table](link-tls.md#the-same-results-without-a-profile) say which new theorem replaces each deleted
one.

## Run it

Use the pinned Lean and Rust toolchains on Linux x86-64 with GNU binutils, LLD, GCC and G++.

```sh
export LEAN_PATH=$(mktemp -d)
cargo build --locked -p bald-elf
(cd verification && python3 ../scripts/compile-lean.py --deps --exe LinkReferenceLinker --exe LinkReferenceCompare \
    --exe SystemLinkRunMain --exe SystemLinkUnwindMain --exe SystemLinkThreadMain \
    LinkReferenceCommandProofs SystemLinkMemoryProofs)
ref="$LEAN_PATH/LinkReferenceLinker"
echo 'COUNT_1 { global: *; };' > count.map
echo 'long count = 17;' | gcc -x c -fPIC -c -o count.o -
echo 'extern long count; long *ptr = &count;' | gcc -x c -fPIC -c -o ptr.o -
"$ref" -o libcount.so -shared -soname libcount.so --version-script count.map count.o
"$ref" -o libptr.so -shared -soname libptr.so ptr.o libcount.so
LD_LIBRARY_PATH=. python3 -c 'import ctypes as c; print(c.POINTER(c.c_long).in_dll(c.CDLL("./libptr.so"), "ptr")[0])'
```

`LinkReferenceCompare` checks a file of any linker, also of this one:

```sh
"$LEAN_PATH/LinkReferenceCompare" libptr.so -shared -soname libptr.so ptr.o libcount.so
ld.bfd -shared -soname libptr.so -o other.so ptr.o libcount.so
"$LEAN_PATH/LinkReferenceCompare" other.so -shared -soname libptr.so ptr.o libcount.so
```

A program without the C library has a `_start` of its own. This one uses the result of a library function
as its exit status:

```sh
echo 'ANSWER_1 { global: *; };' > answer.map
echo 'int answer(void) { return 42; }' | gcc -O2 -x c -c -fPIC -fno-asynchronous-unwind-tables -o answer.o -
"$ref" -o libanswer.so -shared -soname libanswer.so --version-script answer.map answer.o
as --64 -o start.o <<'EOF'
.text
.globl _start
_start:
  call answer@PLT
  mov %eax, %edi
  mov $60, %eax
  syscall
EOF
pie="-pie --dynamic-linker /lib64/ld-linux-x86-64.so.2"
"$ref" -o app -rpath '$ORIGIN' $pie start.o libanswer.so
./app || test "$?" = 42
```

Each [test](#tests) takes the linker, and most also take Bald. They look for the other programs in the
same directory:

```sh
python3 verification/link_dynamic.py "$ref" --bald target/debug/bald-elf
```

### Rebuild from a previous image

`--repair PREVIOUS` updates an earlier file with [a queue of stores](link-history.md#incremental-elf-writes-in-lean).
The previous file can hold anything, and the result or error is that of a new link:

```sh
echo 'long count = 19;' | gcc -x c -fPIC -c -o count.o -
"$ref" --repair libcount.so -o next.so -shared -soname libcount.so --version-script count.map count.o
```

It prints the number of stores, which are made in memory. The command then writes the complete file. This works for
all kinds of output. [`LinkDeltaPlanned`](../verification/LinkDeltaPlanned.lean) proves it for any sequence of edits
of a [whole project](link-dynamic-history.md), in which an edit can also read the libraries that earlier ones made.

- [The repair test](../verification/link_dynamic_repair.py) compares each updated file with a new link. It covers
  hash styles, thread-local providers and users, packed relocations and glibc programs, also when nothing changes.
- [The language test](../verification/link_language_history.py) replaces a library that throws C++ exceptions or
  Rust panics under a caller that stays the same. The Lean linker and Bald, with and without incremental links, have
  to give the same results. The comparison has to notice a damaged unwind index, and a repair has to restore it.

### Calling the library from C

For a program with glibc, let `gcc` call the linker. It adds the startup files and `libc.so.6`:

```sh
mkdir -p bin && ln -sf "$ref" bin/ld
gcc -O2 -fPIE -x c -c -o main.o - <<'EOF'
#include <stdio.h>
extern int answer(void);
int main(void) {
    int result = answer();
    printf("answer=%d\n", result);
    return result;
}
EOF
gcc -Bbin/ -pie -Wl,-rpath,'$ORIGIN' -o client main.o libanswer.so
./client || test "$?" = 42
```

| Test | What it covers |
| --- | --- |
| [link_dynamic_c.py](../verification/link_dynamic_c.py) | C programs of several objects with versioned data, shared pointers and calls through PLT and GOT, also under `LD_PRELOAD` |
| [link_dynamic_app.py](../verification/link_dynamic_app.py) | A versioned library called from C, and from a C++ destructor and a Rust `Drop` on return and while unwinding. `LD_PRELOAD` replaces a function of the program or of its library by version |

Code can also reach an imported function by a near conditional jump (`0f 80` to `0f 8f`) with an
`R_X86_64_PLT32` relocation. Clang 18 does so for a tail call to `abort` in a destructor.
[A test](../verification/link_libc_tls_unwind.py) runs both ways of this jump.

### COPY relocations in a PIE

A program compiled with `-fPIE` reads the variable of a library directly, so it needs a copy:

```sh
echo 'extern long count; int main(void) {return count;}' | gcc -O2 -fPIE -x c -c -o reader.o -
gcc -Bbin/ -pie -Wl,-rpath,'$ORIGIN' -o reader reader.o libcount.so
readelf -Wr reader
```

- All names of one address in one library share a copy, also two versions of the same name. The program has to
  export every name that the library has for it. Otherwise the library keeps using its own storage.
- Equal addresses in two libraries mean nothing. These are different variables.
- The copy has to be large enough for the largest of the names, and the relocation must ask for that name.
  LLD can copy too little here.
- A protected variable or one without a size cannot be copied.

[One test](../verification/link_dynamic_copy.py) covers versions, self-pointers and what the library sees of the
program's writes, and [another](../verification/link_dynamic_copy_alias.py) the names of a copy.
[`SystemLinkCopy`](../verification/SystemLinkCopy.lean) has [the theorems](system-link.md#in-memory).

### GNU indirect functions

A `STT_GNU_IFUNC` symbol names code that returns the address of the function:

```sh
cat > dispatch.c <<'C'
static int impl(void) { return 42; }
static int (*choose(void))(void) { return impl; }
int answer(void) __attribute__((ifunc("choose")));
C
gcc -O2 -fPIC -c dispatch.c -o dispatch.o
"$ref" -o dispatch.so -shared -soname dispatch.so dispatch.o
python3 -c 'import ctypes; print(ctypes.CDLL("./dispatch.so").answer())'
```

- A reference that another module can bind keeps the name in its relocation, so a plain function can replace an
  indirect one. A local, hidden or symbolically bound one, or one of the program itself, gets an IRELATIVE relocation.
- A resolver can read a variable through the GOT, so the relocations of that data have to come first.
- GNU ld can give code the address of a PLT entry for the function while data holds the selected address.

`SystemLinkRunMain resolves` runs the resolvers of our own link from the bytes of the files, in the
[machine model](dyn-machine.md), with a limit on the instructions of each:

```sh
echo 'extern int answer(void); int call(void) { return answer(); }' | gcc -O2 -fPIC -fplt -x c -c -o call.o -
"$LEAN_PATH/SystemLinkRunMain" resolves 32 --with=dispatch.so -shared -soname call.so call.o dispatch.so
```

It prints a line for each run: `eager`, `lazy` or `cached`, then the place of the relocation, the address of the
resolver, its result and the word in memory at the end.

| Option | Meaning |
| --- | --- |
| `--with=LIBRARY` | A library that is loaded too |
| `--call=ADDRESS` | The place of a late call, in order and with repetitions |
| `--uncached` | Models `LD_BIND_NOT=1`: each late call runs its resolver again, and the slot keeps its first value |
| `--host=FILE` | The program that opens a plugin |
| `--libc` | Leaves libc out of the model |

glibc runs the immediate relocations of the files in reverse order of discovery, and those of one file in the
order of its table.

[The main test](../verification/link_dynamic_ifunc.py) covers versions, `LD_PRELOAD`, copies, packed relocations
and repairs. It also compares [each run](../verification/link_dynamic_resolvers.py) with the words that glibc stores,
for a resolver whose result depends on how often it ran, and has resolvers that the model must reject.

## Regular objects

- A shared object still calls its own public function through the PLT, and a pointer to it still has a symbol
  relocation, so that another module can take the function over. A direct PC-relative reference to a public
  variable of the shared object itself is an error.
- References to local labels and hidden definitions are bound at link time. Pointers to them get RELATIVE relocations.
  A program binds its own definitions like that.
- Zero-filled sections at the end of the writable segment take no room in the file.
- A comparison such as `cmpq $0, f@GOTPCREL(%rip)` has an immediate behind the address field, so its addend is -5
  and not -4.
- For each name, a strong definition wins over a tentative one, and that over the first weak one. Two strong ones
  are an error.
- Tentative definitions (`-fcommon`) get the largest size and the largest alignment that any object asks for.
  GNU ld loads an archive member that initializes one. LLD keeps the tentative definition.
  An `--as-needed` library that initializes one stays, too, unless an object wants the name hidden or protected.
- If a library's data replaces a tentative definition and an object also has a weak definition of the name, GNU ld makes no copy of the variable in an executable
  and stops with "unresolvable relocation". The Lean linker and Bald make it, and the program and the library share the variable.
- An object that wants a name hidden or protected keeps a library's data from replacing a tentative definition if it comes before the library, but only in GNU ld and Bald. The Lean linker reports
  that the hidden symbol is defined in the library. If the object comes after both, all three stop with an error.
- An unversioned weak reference can stay undefined. Its GOT word is then zero, and the code has to test for that.
  A strong reference to the same name in another object makes the import strong.
- `STB_GNU_UNIQUE`, which GCC uses for C++ inline variables, keeps its binding, and the file gets the GNU OS/ABI
  mark. The [namespace model](dyn-namespace.md) has the lookup of such names.
- Later copies of a COMDAT group are dropped with their unwind records. A group without `GRP_COMDAT` only keeps
  its sections together for `--gc-sections`.

A position-independent program (`DF_1_PIE`) can be a program or a host, but not a library. glibc refuses to load
it as one, also indirectly, even if it has a SONAME. The linker refuses it too.

## Packed relative relocations

`-z pack-relative-relocs` puts the RELATIVE relocations of even addresses into a [RELR table](relr-proof.md). Their
addends are in the relocated words. Odd addresses keep RELA entries. `-z nopack-relative-relocs` takes the option
back. `--pack-dyn-relocs=relr` and `=none` are a separate setting, which only counts without the first option.

glibc wants a program with such a table to ask for version `GLIBC_ABI_DT_RELR` of `libc.so.6`. No symbol goes with
this request. `--pack-dyn-relocs=relr` does not add the request, in LLD or here, so glibc refuses a program linked with
only that option.

[The test](../verification/link_dynamic_relr.py) reads the table with a decoder of its own and compares the loaded
pointers for all four linkers. It covers full and partial bitmaps, gaps, an odd address, a shared GOT word and
callback arrays.

## Startup and shutdown

A shared object can have `.init_array` and `.fini_array`, and a program `.preinit_array` too. Entries follow
their numeric priority and then the input order. `.fini_array` runs backwards. An entry can point to a local function
or to one that another module defines. A linker accepts a zero entry, but a loader would call it.

A program with a `_start` of its own only has its `.preinit_array` run by the loader. Its other arrays belong
to the C library's startup code, and an `exit` system call skips the finalizers.

[The test](../verification/link_dynamic_arrays.py) records the order in programs and in libraries that are opened
several times, with `LD_PRELOAD` and all ways of binding.

## Scope and guarantees

[System links](system-link.md#what-a-successful-link-means) say what holds for each output. This section is about
single options.

### Visibility and symbolic binding

- A declaration in another object can also hide or protect a definition. A hidden reference cannot use the
  definition of a library.
- Other modules find a protected definition, but the file itself always uses its own.
- `-Bsymbolic-functions` binds a library's own functions in it, `-Bsymbolic` all its definitions, and `-Bno-symbolic`
  none. The last one counts. The names are still exported. `-Bsymbolic` also sets `DF_SYMBOLIC`, which makes the
  loader look into the library itself first.

### Host-provided definitions in plugins

A shared object can leave names without a version open for the program that loads it. `-z defs` or `--no-undefined`
forbids that, `-z undefs` allows it, and the last one counts. The file gets no dependency for such a name.

To check a plugin against the program that opens it, use
`SystemLinkRunMain opens --host=FILE [--with=LIBRARY]... ARGUMENT...`. It takes the plugin's linker arguments and
[finds each open name](system-link.md#in-memory). The program and all that it started with come first in the
search, breadth first by DT_NEEDED, and then the plugin with its new libraries. A library that both use is loaded once
and keeps its first place. A called name has to be a function in executable memory. libc and the loader are left out.

A program needs `-E` to export its own definitions to plugins, unless a library that it links with mentions them.
With `--gc-sections`, only live references have to be found.

[The test](../verification/link_dynamic_host.py) opens plugins of all linkers in programs of all linkers. It has open
data, functions, [resolvers](../verification/link_dynamic_host_ifunc.py) and
[dependencies of the program](../verification/link_dynamic_host_scope.py), and rejects missing, hidden and wrong
definitions.

### Selecting direct dependencies

`--as-needed` applies to the libraries after it. Such a library only stays if something needs it, and a weak
reference is not enough.

| | GNU ld (default, `--flavor ld.bfd`) | LLD (`--flavor ld.lld`) |
| --- | --- | --- |
| Which objects count | Those before the library | All |
| References of other libraries | Strong ones of the libraries kept before it, unless one of these names the library in its DT_NEEDED | Ignored |
| With `--gc-sections` | A dead reference still keeps the library | Only live references keep it |
| Archives | Searched where they stand | Earlier ones stay available for later objects |

- DT_NEEDED has each kept library once, in the order of the search.
- A library without DT_SONAME is named by the path on the command line, exactly as written.
- `-rpath-link DIR` says where to find the libraries that other libraries need. They do not become direct dependencies.
- Without `-E`, a program exports what a library of the link mentions. LLD also counts libraries that
  `--as-needed` dropped.

| Test | What it covers |
| --- | --- |
| [link_dynamic_needed.py](../verification/link_dynamic_needed.py) | Both orders against GNU ld, LLD and Bald, with weak, versioned, collected and repeated inputs |
| [link_dynamic_tls_needed.py](../verification/link_dynamic_tls_needed.py) | The same for thread-local variables |
| [link_dynamic_archives.py](../verification/link_dynamic_archives.py) | A caller, an archive and a library in every order. Compares exports, dependencies and results in 432 cases |
| [link_dynamic_gc.py](../verification/link_dynamic_gc.py) | What `--gc-sections` keeps for exports, callbacks and libraries, and weak references next to dead strong ones |

With `--all-definitions`, the archive test has 4,800 cases with other versions and weak definitions. Its function
`gap` lists where our linker differs from GNU ld or LLD. In its GNU mode, Bald can also take a definition from an
earlier archive if nothing else has it.

### Finding libraries at runtime

`-rpath DIRS` takes directories with colons between them. Several options are joined. GNU ld drops repeated ones and
LLD keeps them. An empty path gives an empty DT_RUNPATH with GNU ld and none with LLD. `$ORIGIN` stands for the
directory of the file that asks, so quote the dollar sign.

| | DT_RUNPATH (default) | DT_RPATH (`--disable-new-dtags`) |
| --- | --- | --- |
| Searched | After `LD_LIBRARY_PATH` | Before `LD_LIBRARY_PATH` |
| Applies to | What the file itself needs | Also what its libraries need, unless a library has a DT_RUNPATH |

[The test](../verification/link_dynamic_path.py) compares the [search model](dyn-search.md) with glibc for all of this,
and with a missing library.

### Dynamic lookup tables

`--hash-style` is `both` (default), `sysv` or `gnu`. The GNU table only covers exports.

A loader does not need the section headers of a library, but a linker does. The linker therefore refuses a library
without them, as GNU ld does. `SystemLinkRunMain both` reads such a library as the loader would. The GNU table alone
does not say how many symbols there are, so the number comes from [the table behind them](dyn-hash.md).

[The test](../verification/link_dynamic_hash.py) looks names up in all three styles, damages each table, and
reads libraries of all linkers without section headers.

### Version definitions and imports

```sh
echo 'COUNT_1 { global: count; local: *; };' > count.map
"$ref" -o mapped.so -shared -soname mapped.so --version-script count.map count.o
```

- `.symver previous,op@API_1,remove` and `.symver current,op@@API_2,remove` export two functions as `op`. The
  second is the default, which a plain `op` finds. `op@VERSION` in an object needs exactly that version, and a
  library of the link has to define it.
- `name@` without a version is an unversioned export that a linker does not find by the plain name. The loader does.
  In a file with versions it has the version word `0x8001`.
- A script has one anonymous block, or named blocks whose parents come first. An exact name wins over a pattern, and
  a lone `*` comes last.
- GNU ld takes a quoted name literally. LLD reads patterns in quotes too, and rejects `[z-a]` and an open bracket.
- GNU ld leaves other patterns to glibc's `fnmatch`, in the C locale. In a broken class, only members before the break can match: `[[-` is a name, but `[a-` matches nothing.
  Both linkers follow this, except that glibc reads the rest of a class differently after a match if it contains `[=`, or a named class right after a dash. A GNU version script cannot contain `=`.
- If every wildcard of a pattern is escaped, it is a name for GNU ld, and comes before all wildcards.
- GNU ld refuses a pattern that is global in one node and local in another, but takes both within one node. LLD takes both.
- Brackets don't hold a word together: `[b; c]` is `[b` and `c]`.
- A dynamic list with `foo` has `foo@@V` too, but not `foo@V`. GNU ld forgets the former (PR ld/34958). Its wildcards see the whole name: `*V` lists `foo@@V`. LLD's never list `foo@@V`.
- LLD reads a quoted wildcard as a name only within `extern`.
- [VersionScriptCases](../verification/VersionScriptCases.lean) has examples.
- GNU ld writes the parents of a version in reverse order and marks an empty version as weak. LLD allows one parent and
  does not write it. No loader reads parents.

| Test | What it covers |
| --- | --- |
| [link_dynamic_versions.py](../verification/link_dynamic_versions.py) | Two versions of a function and a variable, `dlvsym`, and exchanged version numbers |
| [link_dynamic_script.py](../verification/link_dynamic_script.py) | Exports, parents and local names of scripts, and wrong scripts |
| [link_dynamic_patterns.py](../verification/link_dynamic_patterns.py) | Patterns in both flavors, also against names that contain wildcards |
| [dyn_version_native.py](../verification/dyn_version_native.py) | `name@`, weak versions and parents, [as glibc and the reader see them](dyn-version.md) |

### Read-only pages after relocation

`-z relro` is the default. It protects `.dynamic`, `.got`, `.data.rel.ro`, the initial thread-local data and the
callback arrays. With `-z now` that includes `.got.plt`. With `-z lazy`, the slots of late functions stay writable.

glibc rounds both ends of `PT_GNU_RELRO` down to a page. So bytes before the start can become read-only, and an
incomplete last page stays writable. [`DynRuntimeRelro`](../verification/DynRuntimeRelro.lean) covers this for loaded
groups: the slot of a late function must not be on a protected page.
[The test](../verification/link_dynamic_relro.py) asks Linux for the access of each page, and
[another](../verification/link_dynamic_resolver_pages.py) moves both ends of the range.

### Binding time and loader flags

| Option | Dynamic flags | Effect |
| --- | --- | --- |
| `-z now` | `DF_BIND_NOW`, `DF_1_NOW` | All functions are bound at startup, as with `LD_BIND_NOW`. `-z lazy` binds them at their first call. |
| `-z origin` | `DF_ORIGIN`, `DF_1_ORIGIN` | The file uses `$ORIGIN` |
| `-z nodelete` | `DF_1_NODELETE` | `dlclose` does not unload it |
| `-z nodlopen` | `DF_1_NOOPEN` | `dlopen` fails, unless the program already started with it |
| `-z unique` | `DF_GNU_1_UNIQUE` in `DT_GNU_FLAGS_1` | `dlmopen` uses the copy of the library that is there |

`-z nodelete` and `-z nodlopen` mean nothing in a program, and GNU ld leaves them out there.
[The test](../verification/link_dynamic_flags.py) opens and closes such libraries, directly and as dependencies, and
compares with the [namespace model](dyn-namespace.md).

## Programs that run the same way

`SystemLinkRunMain STATUS FILE ...` runs a freestanding program of another linker and our own link of the same command
in an interpreter, and compares what both do. [System links](system-link.md#in-memory) have the theorems (`SameRun`).
With the files of the example above:

```sh
mkdir -p gnu
ld.bfd -shared -soname libanswer.so --version-script answer.map -o gnu/libanswer.so answer.o
ld.bfd -rpath '$ORIGIN' $pie -o gnu/app start.o gnu/libanswer.so
"$LEAN_PATH/SystemLinkRunMain" 42 gnu/app --with=libanswer.so --against=gnu/libanswer.so \
    -z lazy -rpath '$ORIGIN' $pie start.o libanswer.so
```

- **Instructions.** The [interpreter](../verification/LinkReferenceDynamicChainStep.lean) has integer operations,
  branches, nested and tail calls, and [loads and stores](../verification/LinkReferenceDynamicChainOperand.lean) of 1,
  2, 4 or 8 bytes. It rejects others, and system calls other than `exit` and `exit_group`. Registers start with
  unknown values, and using one as an address or stored value fails. An object pointer stays one through registers and
  calls.
- **Calls.** A called function has to be public, with a size, in executable memory. Up to six integers or object
  pointers go in, and an integer in RAX comes out.
- **Memory.** Each [access](../verification/LinkReferenceDynamicChainMemory.lean) has to stay in a public object, away
  from relocated words. A store needs memory that is writable after startup. The trace has all names, versions and
  offsets that cover a byte, and a later load sees the last store under any name.
- **Startup.** First the program's `.preinit_array` runs. Then glibc goes through the libraries from the end of the
  breadth-first list, but
  [initializes what a library needs before it](../verification/LinkReferenceDynamicChainStartupOrder.lean). Each runs
  DT_INIT and then its array. A cycle of libraries with initializers is rejected. A callback has to return with a
  balanced stack.
- **Limit.** Each instruction and callback is a step. The limit starts at 1,024 steps and doubles up to about two
  million. `--max-steps=N` sets a fixed one. The two programs can need different numbers of steps.

If the runs differ, the error names
[the first event that differs](../verification/LinkReferenceDynamicChainDifference.lean). The return value of a
function counts in full, although the exit status only has its low byte. Two runs can also differ just in which names
a store changes. The result says nothing about initial values that nothing reads. Use `LinkReferenceCompare` for
those.

| Test | What it covers |
| --- | --- |
| [link_dynamic_exit.py](../verification/link_dynamic_exit.py) | Calls through PLT and GOT, and libraries or programs that the interpreter has to reject |
| [link_dynamic_chain.py](../verification/link_dynamic_chain.py) | Nested calls, tail calls, pointers as arguments, loads and long loops |
| [link_dynamic_writes.py](../verification/link_dynamic_writes.py) | Stores, overlapping names, zero-filled storage, and stores outside of an object |
| [link_dynamic_startup.py](../verification/link_dynamic_startup.py) | The order of initializers in all linkers' programs, damaged arrays, cycles, and two harmless initializers in another order |
| [link_dynamic_integration.py](../verification/link_dynamic_integration.py) | A C++ inline variable from an archive, initializers across libraries, and a change that the exit status hides |

## Joint publication of code and data

For a program with its libraries, compare each file with its own command. All files then ask for and define the same
names, so the loader makes the same choices everywhere. `SystemLinkRunMain programs`
[compares a whole group](system-link.md#in-memory), and
[another command](dyn-proof.md#checking-a-graph-of-code-and-data-publications) takes the recorded links of a program and
all its libraries.

These tests build groups with GNU ld, LLD, Bald and the Lean linker and damage the files:

| Test | What it covers |
| --- | --- |
| [link_dynamic_code.py](../verification/link_dynamic_code.py) | Functions with versions. Changed code, sizes, bindings and versions of a library |
| [link_dynamic_scope.py](../verification/link_dynamic_scope.py) | Two libraries that use a third. Changes of a lookup or an addend that keep the libraries and their order |
| [link_dynamic_pointers.py](../verification/link_dynamic_pointers.py) | Local, weak and versioned pointers, packed or not. Exchanged pointers and sections that overlap |
| [link_dynamic_program.py](../verification/link_dynamic_program.py) | All of this together with hash styles, RELRO and binding times |
| [link_dynamic_mixed_publication.py](../verification/link_dynamic_mixed_publication.py) | Copied variables and indirect functions |

## What the remaining modules prove

The names start with `LinkReferenceDynamic`. [`SystemLinkRun`](../verification/SystemLinkRun.lean) and other
[stages](system-link.md#stages) apply them to planned links.

| Modules | What they say |
| --- | --- |
| [`Chain*`](../verification/LinkReferenceDynamicChainProofs.lean) | A run of the interpreter is one of the program, whichever functions have been bound (`exits`). All sufficient limits give the same trace and status (`terminating`, `unique`). Equal traces leave the same [last stores](../verification/LinkReferenceDynamicChainEffects.lean) (`Twin.writes`), also [at the entry](../verification/LinkReferenceDynamicChainStartupProofs.lean) (`Twin.startup`). |
| [`Exit*`](../verification/LinkReferenceDynamicExitProofs.lean), [`CompareCode*`](../verification/LinkReferenceDynamicCompareCodeProofs.lean) | The same for programs whose calls all go to functions that call nothing (`Twin.exits`, `Twin.functions`) |
| [`CompareScope*`](../verification/LinkReferenceDynamicCompareScopeProofs.lean) | Two groups with equal lookups find the same definitions (`Twin.equivalent`), and each GOT word or call has the address of its own (`bound`) |
| [`Host*`](../verification/LinkReferenceDynamicHostProofs.lean) | Which names a plugin leaves open (`obligation`) and what they find in a program (`binding`), also [with indirect functions](../verification/LinkReferenceDynamicHostIndirectProofs.lean) |
| [`Resolver*`](../verification/LinkReferenceDynamicResolverExecutionProofs.lean) | A slot holds what its resolver returned after the earlier ones ran. [More in the machine model](dyn-machine.md#executing-the-reference-writers-resolvers) |
| [`TlsScope*`](../verification/LinkReferenceDynamicTlsScopeProofs.lean), [`TlsCrt*`](../verification/LinkReferenceDynamicTlsCrtProofs.lean) | [Library search](link-tls.md#library-search) and startup callbacks of a program with thread-local variables |
| [`VersionScript*`](../verification/LinkReferenceDynamicVersionScriptProofs.lean), [`VersionPattern`](../verification/LinkReferenceDynamicVersionPattern.lean) | Patterns match as the [glob language](../verification/DynScriptGlob.lean) says (`matched`), and the parents of versions have no cycle (`acyclic`) |
| [`Selection*`](../verification/LinkReferenceDynamicSelectionProofs.lean), [`Archives*`](../verification/LinkReferenceDynamicArchivesProofs.lean), [`Weak*`](../verification/LinkReferenceDynamicWeakProofs.lean), [`Common*`](../verification/LinkReferenceDynamicCommonProofs.lean), [`Gc*`](../verification/LinkReferenceDynamicGcOrdinaryProofs.lean), [`PieExport*`](../verification/LinkReferenceDynamicPieExportProofs.lean) | Selection of libraries, archive members, definitions, sections and exports, as separate functions. [Planned links](system-link.md#which-inputs-it-has) have theorems of their own, and [the roadmap](lean-linker-roadmap.md#stream-112-input-selection-proofs) says where the two differ |
| [`Patch`](../verification/LinkReferenceDynamicPatch.lean), [`Pack*`](../verification/LinkReferenceDynamicPackProofs.lean) | Fast replacements for slow list functions give the same result (`patched_eq`, `filled_eq`) |

The model stands for the loader. Tests compare it with glibc, whose own code is not part of the proofs.

## Tests

`scripts/check-relr-proof.sh --dynamic` runs the tests of this document. It also lists the modules that some of them
need besides the programs above. Those that no section above has are:

| Test | What it covers |
| --- | --- |
| [link_dynamic.py](../verification/link_dynamic.py) | Exports, versioned imports, PLT calls and two libraries that share a third. Damaged tables, calls and slots |
| [link_dynamic_admission.py](../verification/link_dynamic_admission.py) | A PIE in the place of a library, for the linker, the models and glibc |
| [link_dynamic_common.py](../verification/link_dynamic_common.py) | Tentative definitions in every kind of output, archives, collection and repairs |
| [link_dynamic_got.py](../verification/link_dynamic_got.py) | Loads, calls and jumps through the GOT, with and without relaxation |
| [link_dynamic_local.py](../verification/link_dynamic_local.py) | PC-relative references, local pointers and jump tables |
| [link_dynamic_objects.py](../verification/link_dynamic_objects.py) | Several objects, large zero-filled arrays and definitions that `LD_PRELOAD` replaces |
| [link_dynamic_publication.py](../verification/link_dynamic_publication.py) | [Bald's libraries](dyn-proof.md#checking-lean-and-bald-together) that only have data |
| [link_dynamic_soname.py](../verification/link_dynamic_soname.py) | Libraries without a SONAME |
| [link_dynamic_symbolic.py](../verification/link_dynamic_symbolic.py) | `-Bsymbolic` and its variants under `LD_PRELOAD` |
| [link_dynamic_unique.py](../verification/link_dynamic_unique.py) | `STB_GNU_UNIQUE` and COMDAT groups in both input orders |
| [link_dynamic_unwind.py](../verification/link_dynamic_unwind.py) | Unwind tables of ordinary files and of the PLT. Other tests call it |
| [link_dynamic_visibility.py](../verification/link_dynamic_visibility.py) | Hidden and protected definitions |
| [link_dynamic_weak.py](../verification/link_dynamic_weak.py) | Weak definitions and missing weak imports |
| [link_dynamic_history.py](../verification/link_dynamic_history.py), [link_dynamic_project.py](../verification/link_dynamic_project.py) | [Incremental links](link-dynamic-history.md) |
