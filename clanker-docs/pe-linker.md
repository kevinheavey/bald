# The Lean linker for PE

`PeLinkMain` links Windows x64 programs from the command that `clang` or MinGW
`gcc` passes to its linker. It acts as `lld-link` if called by that name and as
GNU `ld` or `ld.lld` otherwise. It joins the [readers, resolution and table writers](link-pe.md),
the [relocations](pe-relocations.md) and the checkers of
[images](link-pe-image.md) and [runtime tables](pe-runtime.md).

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
| `PeLinkPrepare` | Turn everything that a linker makes up into sections and symbols of ordinary objects |
| `PeLinkPlan` | Choose live sections and give each an address. Compute relocated fields |
| `PeLinkWrite` | Write headers, sections, base relocations and exception rows |
| `PeLinkAudit` | Read the finished bytes back and check them against the plan |
| `PeLinkSystem` | All of these steps as one function, `link`, that `PeLinkMain` runs |

`PeLinkPrepare` keeps the later steps simple. A short import record becomes the
`.idata$` sections and the thunk that an older import library would contain. Common symbols
become `.bss` sections. `__ImageBase`, the constructor lists and the empty
list of pseudo relocations that MinGW's startup code reads become symbols of an
object of the linker's own.

## What a successful link means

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
  parts after `$` in order.
- The base relocations are exactly the absolute pointers of the inputs, or
  there are none if the base is fixed.
- The exception directory has exactly the rows of the live sections, sorted. A function
  in the image that has a row in its object file still has it. No relocation refers to
  a row, so nothing else would notice a lost one.
- The loader fills every import slot and writes no import anywhere else. Each
  import record gets the name and library that it asks for.
- `_tls_used` is the thread-local directory, and its template holds every `.tls` section.

## What is proved

`link` is an ordinary function when it runs on a fixed set of files.
`link_exact` in [PeLinkSystemProofs](../verification/PeLinkSystemProofs.lean) says that if it
succeeds, its output passed the audit, and the definitions in it are those that symbol resolution chose
from the inputs, with none missing. The rest follows from that:

| Theorem | Meaning |
| --- | --- |
| `Resolved.run_exact` | Each name that a file needs has a definition in some file of the link |
| `kept_exact` | Each live section is in the image |
| `link_runs` | `Runs` holds after Windows loads the image at any address it allows and binds its imports. Memory then has the bytes of the inputs, fields that depend on the base have moved with it, and each import record's slot holds the imported address |
| `relative_exact`, `pointer_exact` | A call or a pointer in the loaded program reaches S + A |
| `target_exact` | S is where the image has the section of the chosen definition |
| `order_exact` | In an output section, a smaller name comes first, so `.CRT$XCA` is before `.CRT$XCU` |
| `unwind_exact` | Windows finds each function's own exception row, and its record is sound |
| `guarded_exact` | That holds for every function in the image that has a row in its object file. The row's start, end and record are S + A of its relocations |
| `handler_exact` | The routine that a record names, such as `__C_specific_handler`, is the chosen definition |

The last two are in [PeLinkUnwindProofs](../verification/PeLinkUnwindProofs.lean).

These trust the model of the loader in [PeLinkImageProofs](link-pe-image.md) and the `sectionAt`
meaning of input files. It is tested and not proved that:

- option parsing, library search and `/alternatename` do what LLD does
- the choice of live sections is right. An omitted section that something refers to is an
  error, but one that nothing refers to would go unnoticed, unless it holds exception rows
- `PeLinkPrepare` builds the right sections for an import record. The audit does check the resulting import

## Tests

[pe_link_programs.py](pe-link-programs.md) links the corpus and runs it.
[pe_link_system.py](../verification/pe_link_system.py) covers options, directives and errors with small
programs. Their headers must be as LLD writes them, or GNU ld for its command line, and
all linkers' programs must return the same number.

## Exceptions

Rows are the sections that are called `.pdata` before `/merge`. They stay rows in
whatever section they end up, and nothing that is merged into `.pdata` becomes one. The
directory covers only them. Both ways of merging once broke: the first left
out the directory, so that no exception was caught.

The corpus covers C++ exceptions of GCC and Clang, those of Microsoft's ABI with
their handlers in `vcruntime140.dll`, `__try`, and unwinding through every kind of frame.
Programs that throw across a DLL need stream 35, and shared libstdc++ needs stream 37.

## Limits

These are errors:

- DLL output and exports (stream 35), other machines (38 and 39) and delayed loading.
- Data of a DLL that is used without `dllimport`. Shared libstdc++ needs this, so
  C++ programs link only with `-static` (stream 37).
- `/debug`, since PDB files are not planned. DWARF sections are kept.
- Exception rows that overlap, as LLVM 18 writes for `.seh_startchained`. Windows' binary
  search then misses part of the outer function. LLD and Bald copy them.
- `/guard:cf` and `/guard:ehcont`.
- A 32-bit absolute address in an image that can move. LLD accepts it, but the
  program breaks if Windows loads it above 4 GiB.

The output has no COFF symbol table. Resources must come from one object file,
since resource trees are not merged. The audit rejects the result otherwise.
