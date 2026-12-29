# The Lean linker for PE

`PeLinkMain` links Windows programs and DLLs for x64, i386 and ARM64 from the command that `clang` or MinGW
`gcc` passes to its linker. It acts as `lld-link` if called by that name and as
GNU `ld` or `ld.lld` otherwise. Which library members it loads and which weak definition counts also [depends on the name](pe-link-claim.md#names-of-linkers). It joins the [readers, resolution and table writers](link-pe.md),
the [relocations](pe-relocations.md) and the checkers of
[images](link-pe-image.md) and [runtime tables](pe-runtime.md). The machine comes from `-m` or `/machine`, or else from the first object.

```sh
cd verification
export LEAN_PATH=$(mktemp -d)
python3 ../scripts/compile-lean.py --deps --exe PeLinkMain
ln -s PeLinkMain "$LEAN_PATH/ld.lld"
clang --target=x86_64-w64-mingw32 -fuse-ld=lld -B"$LEAN_PATH" hello.c -o hello.exe
```

## From a command to a file

| Module | Step |
| --- | --- |
| `PeLinkOptions` | Both command lines and `.drectve` directives, read into one `Job` |
| `PeLinkGather` | Find and read files, choose definitions, and repeat while files ask for more libraries |
| `PeLinkExports`, `PeLinkMerging`, `PeLinkExportAll` | Read `/export` and module definition files, and choose what a MinGW DLL exports by default |
| `PeLinkDelay` | The tables and code for a DLL that is loaded at the first call |
| `PeLinkPrepare` | Turn everything that a linker makes up into sections and symbols of ordinary objects |
| `PeLinkReach` | Add [stubs](#arm64) for ARM64 branches that are too far from their targets |
| `PeLinkPlan` | Choose live sections and give each an address. Compute relocated fields |
| `PeLinkWrite` | Write headers, sections, base relocations and exception rows |
| `PeLinkAudit` | Read the finished bytes back and check them against the plan |
| `PeLinkLibrary` | Write the import library of a DLL |
| `PeLinkSystem` | All of these steps as one function, `link` |
| `PeLinkClaim` | `Call.link`: this function, and [a check](pe-link-claim.md) of the file against the command and the inputs. `PeLinkMain` runs it |

`PeLinkPrepare` keeps the later steps simple. A short import record becomes the
`.idata$` sections and the thunk that an older import library would contain. Common symbols
become `.bss` sections. `__ImageBase`, the constructor lists and the empty
list of pseudo relocations that MinGW's startup code reads become symbols of an
object of the linker's own.

### Symbols and debug information

The GNU command line writes a COFF symbol table unless `-s` is given, as LLD does, and `lld-link`
does for `/debug:dwarf` and `/debug:symtab`. Rust finds the names in a backtrace there. The table has every
symbol in the image except those that name whole sections. DWARF sections are kept.

`/debug` asks for a PDB file, which is not planned. It gives a warning and keeps unused sections, as
LLD does by default then. `cargo` and `clang -g` ask for one, so an error would stop most debug builds.

### Runtimes

C++ and Rust programs link with MinGW's runtimes, static or shared, and with Microsoft's. The latter
is tested with [other libraries of the same names](pe-link-programs.md#limits).
Thread-local variables need nothing beyond `_tls_used`, the order of `.tls$` and `.CRT$XL` sections
and section-relative relocations.

## DLLs

An export comes from `/export`, a module definition file or a `.drectve`
directive. [If several give one name](pe-link-claim.md#exports-that-are-asked-for-twice), the rules depend on the linker. A MinGW DLL without any of them exports
every definition, except those that LLD leaves out: the names and libraries
in `PeLinkExportAll`. An export keeps its symbol in the image. Exports without an ordinal are
numbered in order of name from one after the highest ordinal that was asked for.

The import library is an archive of short records and the three objects
that hold the ends of import tables, which MSVC's linker and GNU ld need. `lld-link`
writes it next to a DLL, and `--out-implib` asks for it with MinGW.
It is only written if this linker's own reader gets the records of the exports back from it.

MinGW linkers also take a DLL itself in place of its import library. `readLibrary` turns
it into the records that the library would hold.

### Data of a DLL without `dllimport`

MinGW code can use a DLL's data as if it were its own. Shared libstdc++ needs this
for its virtual tables. If nothing defines a name `X` but `__imp_X` exists or a library has it,
`PeLinkResolve` adds a file that makes `X` a weak name for `__imp_X`. Each use of `X` then gets
the address of the import slot. `PeLinkPrepare` lists these fields between `__RUNTIME_PSEUDO_RELOC_LIST__`
and `__RUNTIME_PSEUDO_RELOC_LIST_END__`, and MinGW's startup code adds the distance from
the slot to the data. A part of the list is associative to the section it is about, so unused
sections take their part with them. As in LLD, a program without `_pei386_runtime_relocator` is an error.

The opposite also happens: if only `__imp_X` is missing and a file of the link defines `X`, a slot
is made that holds its address. A library that has `X` is not searched for it.

A 32-bit field only reaches 2 GiB. If Windows loads the DLL further away the
runtime ends the program with a message, whichever linker made it. Clang and GCC use 64-bit
fields for data that could be in a DLL, so this is about assembly and old objects.

### Loading a DLL at the first call

`/delayload:NAME` leaves a DLL out of the import directory. `delayObject` and its
neighbors make the delayed import directory and its tables as sections called `.didat$`. Each slot first
holds the address of a stub, which passes the slot's address to code that all
stubs of the DLL share. That code saves every register that can hold an argument, on ARM64 also `x8`, and
calls `__delayLoadHelper2`, which the program gets from `delayimp.lib` or MinGW's
`libdelayimp.a`. The helper fills the slot, so that later calls go straight to the function.
On x64 and ARM64 the shared code has an exception row, as errors in the helper are exceptions.

A name in `/delayload` that nothing imports is ignored. It is an error if the program uses data of a delayed DLL,
or if its import library is of the old kind, which holds finished tables for loading at startup.

### Names on i386

The names in a DLL lack the underscore of i386 symbols. MSVC's linkers leave it in
`_f@8`, and MinGW's export that as `f@8`. An export of `f` also finds the `__stdcall` function `_f@8` or the
`__fastcall` function `@f@8`. The import library then has the full symbol, which
callers use, with the name that the DLL shows. That is so with `--kill-at` too. LLD's library then has only
`_f`, which calls to `_f@8` do not find in every linker.

## What a successful link means

Every file that `PeLinkMain` writes is right in the sense of [the claim about whole links](pe-link-claim.md) (`Call.link_right`). That compares it with the inputs without using the
plan of this linker. The rest of this section is about the plan.

`Plan.emit` returns bytes only together with a proof of `Facts`, so nothing is
written that failed the audit. The audit reads the file from its headers on, as Windows does.
`Facts` says:

- The file is a well formed image, and its headers say what the command asked for.
- Every live section of the inputs is in memory at the address that relocations
  use. It is aligned, overlaps no other and has at least the access that its flags ask for.
- Its bytes are those of the input, except that each relocated field has the
  value that the [relocation's rule](pe-relocations.md) gives. The rest of it is zero.
  Fields do not overlap.
- Sections of one output section are in order of their full names, which puts the
  parts after `$` in order. As in LLD, MinGW's names of COMDAT sections do not count, since they only
  repeat the name of a function.
- The base relocations are exactly the absolute pointers of the inputs, or
  there are none if the base is fixed.
- The exception directory has exactly the rows of the live sections, sorted. A function
  in the image that has a row in its object file still has it. No relocation refers to
  a row, so nothing else would notice a lost one.
- The list of [exception handlers](#i386) of an i386 program has exactly the ones of the inputs, sorted.
- The loader fills every import slot and writes no import anywhere else. Each
  import record gets the name and library that it asks for.
- The export directory has exactly the names, ordinals, addresses and forwarded names that were asked for.
- `_tls_used` is the thread-local directory, and its template holds every `.tls` section.
- The symbol table has the name and place of each symbol of the inputs that is in the image.
- The runtime's list has exactly the fields that refer to data imported without `dllimport`, each with
  a slot that the loader fills. Nothing changes the list before it is used.

## What is proved

`link` is an ordinary function when it runs on a fixed set of files.
`link_exact` in [PeLinkSystemProofs](../verification/PeLinkSystemProofs.lean) says that if it
succeeds, its image passed the audit, and the definitions in it are those that symbol resolution chose
from the inputs. A name without one has an import instead. The rest follows from that:

| Theorem | Meaning |
| --- | --- |
| `Resolved.run_exact` | Each name that a file needs has a definition in some file of the link |
| `kept_exact` | Each live section is in the image |
| `link_runs` | `Runs` holds after Windows loads the image at any address it allows and binds its imports. Memory then has the bytes of the inputs, fields that depend on the base have moved with it, and each import record's slot holds the imported address |
| `Linked.defined` | Each relocation that refers to a name from another file has a definition of it |
| `relative_exact`, `relative_wraps`, `pointer_exact` | A call or a pointer in the loaded program reaches S + A. On i386, and in [calls that never run](pe-link-claim.md#calls-that-never-run), that is modulo 4 GiB |
| `branch_exact`, `page_exact` | The same for ARM64: a branch, and `adrp` with an `add`, load or store, reach S + A |
| `stretch_exact` | A stub changes nothing else in its object, and a branch that goes there has a stub for its own S + A |
| `stub_exact` | In the loaded program the three instructions of a stub jump to S + A |
| `link_starts` | MinGW's startup code accepts the list. It changes each use of a DLL's data by the distance from slot to data, and nothing else |
| `automatic_exact`, `automatic_relative_exact` | Afterwards a pointer or an instruction reaches the data itself, plus A |
| `offer_exact`, `named_exact` | `GetProcAddress` finds each exported name, at the address of the symbol that it stands for or at the name in another DLL |
| `Library.read_exact` | A later link that reads the import library gets a record for each export |
| `delay_exact` | The slot of a delayed import is in the delayed import directory under the right name, and leads to executable code of the image |
| `target_exact` | S is where the image has the section of the chosen definition |
| `order_exact` | In an output section, a smaller name comes first, so `.CRT$XCA` is before `.CRT$XCU` |
| `unwind_exact` | Windows finds each function's own exception row, and its record is sound |
| `guarded_exact` | That holds for every function in the image that has a row in its object file. The row's start, end and record are S + A of its relocations |
| `handler_exact`, `handler_exact_arm64` | The routine that a record names, such as `__C_specific_handler`, is the chosen definition |
| `handlers_exact` | On i386, Windows accepts exactly the exception handlers that the inputs register |

`guarded_exact` and the theorems about handlers in records are in
[PeLinkUnwindProofs](../verification/PeLinkUnwindProofs.lean), and those about stubs in
[PeLinkReachProofs](../verification/PeLinkReachProofs.lean).

These trust the models of MinGW's startup code (`correct`) and of the loader in [PeLinkImageProofs](link-pe-image.md) and the `sectionAt`
meaning of input files. It is tested and not proved that:

- option parsing, library search and `/alternatename` do what LLD does
- `PeLinkPrepare` builds the right sections for an import record. The audit does check the resulting import
- the shared code of delayed DLLs keeps the arguments. A test's helper destroys all of their registers

## i386

The machine decides the width of pointers, thunks, headers and base relocations. The rest is the same
code and the same theorems, except for these:

- **Names.** C names start with an underscore. `__stdcall` functions also end in `@` and the size of
  their arguments. An entry point is found without that ending. With the GNU command line,
  `_f` can mean `_f@8`, and `_f@8` or `@f@8` can mean `_f`, but only if nothing defines the
  name itself. LLD does only the second and GNU ld both. `--disable-stdcall-fixup` turns this off.
- **Exception handlers.** An object lists its handlers in `.sxdata`. `lowerHandlers` makes one
  sorted list for the load configuration, as `lld-link` does by default. An object that does not promise to list its
  handlers is then an error, unless the command has `/safeseh:no`. If there is no list, the
  headers say that the program has no handlers. MinGW does without all of this.
- **Unwinding.** MinGW's C++ runtime walks `.eh_frame` from `crtbegin.o` up to an empty record in
  `crtend.o`. The section with that record therefore goes last, even after library members that were
  loaded later.
- **Unused names.** With the GNU command line, an undefined name that no relocation uses is
  ignored, as in GNU ld. The headers of libstdc++ need this on i386.

## Tests

[pe_link_programs.py](pe-link-programs.md) links the corpus and runs it.
[pe_link_system.py](../verification/pe_link_system.py) covers options, directives and errors with small
programs. Their headers must be as LLD writes them, or GNU ld for its command line, and
all linkers' programs must return the same number.
[pe_link_headers.py](../verification/pe_link_headers.py) compares all linkers on random header options, definition files and directives.
[pe_link_dlls.py](../verification/pe_link_dlls.py) compares export tables and import libraries with
LLD's for each machine. On x64 and i386, programs that every linker makes with the libraries of every other have to run.
It also covers DLLs as inputs, data without `dllimport` and delayed loading.

## Exceptions

Rows are the sections that are called `.pdata` before `/merge`. They stay rows in
whatever section they end up, and nothing that is merged into `.pdata` becomes one. The
directory covers only them. Both ways of merging once broke: the first left
out the directory, so that no exception was caught.

The corpus covers C++ exceptions of GCC and Clang, those of Microsoft's ABI with
their handlers in `vcruntime140.dll`, `__try`, and unwinding through every kind of frame.
It also covers programs that throw across a DLL and those that use the shared libstdc++.

Clang calls the group of a weak function `F` `.weak.F.default.G`. `.pdata$F` then belongs
to the code in `.text$F`. The audit found that `--gc-sections` dropped such rows.

## ARM64

The machine is that of the command, or of the first object if it does not say. Objects for another
one are an error. These things differ from x64:

- **Branches.** `b` and `bl` reach 128 MiB, `cbz` and `b.cond` 1 MiB, and `tbz` 32 KiB. One that is
  too far goes to a stub at the end of its own section: `adrp x16`, `add x16`, `br x16`. A stub has a
  symbol and relocations like any code of the inputs, so later steps and the audit need no
  special case. Stubs move other sections, so this repeats until every branch reaches.
- **Exception rows** have 8 bytes. The end of the function is in its unwind record, or in the row
  itself if it is packed.
- **Fixed bases.** Windows only loads images that can move. `/fixed` and `/dynamicbase:no`
  are errors, and `--disable-dynamicbase` does nothing, as in LLD.

## Limits

These are errors:

- Statements of a definition file other than `LIBRARY`, `NAME`, `EXPORTS`, `VERSION`, `HEAPSIZE`,
  `STACKSIZE` and `BASE=`, and the export of an absolute symbol.
- Exception rows that overlap, as LLVM 18 writes for `.seh_startchained`. Windows' binary
  search then misses part of the outer function. LLD and Bald copy them.
- `/guard:cf` and `/guard:ehcont`.
- An ARM64 section that is so large that its own end is out of a branch's reach, if the branch needs a stub.
- A 32-bit absolute address in an x64 image that can move. LLD accepts it, but the
  program breaks if Windows loads it above 4 GiB.

The directory of the load configuration is set only if an object of the link already defines
`_load_config_used`. LLD also takes it from LLVM-MinGW's library. Programs run without it.

Resources must come from one object file,
since resource trees are not merged. The audit rejects the result otherwise.
