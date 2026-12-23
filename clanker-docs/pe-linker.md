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
- Sections of one output section are in order of their full names, which puts the
  parts after `$` in order.
- The base relocations are exactly the absolute pointers of the inputs, or
  there are none if the base is fixed.
- The exception directory has exactly the rows of the inputs, sorted.
- The loader fills every import slot, and each import record gets the name and
  library that it asks for.
- `_tls_used` is the thread-local directory, and its template holds every `.tls` section.

## Limits

These are errors:

- DLL output and exports (stream 35), other machines (38 and 39) and delayed loading.
- Data of a DLL that is used without `dllimport`. Shared libstdc++ needs this, so
  C++ programs link only with `-static` (stream 37).
- `/debug`, since PDB files are not planned. DWARF sections are kept.

The output has no COFF symbol table. Resources must come from one object file,
since resource trees are not merged. The audit rejects the result otherwise.
