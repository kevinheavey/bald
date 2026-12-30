# PE/COFF in Lean

This covers reading inputs and, further down, [writing tables](#writing-tables).

[PeLinkRead](../verification/PeLinkRead.lean) reads one COFF object or short
import record for x64, ARM64 or i386.
[PeLinkReadArchive](../verification/PeLinkReadArchive.lean) reads a file named
on a command line, which may be a library, whose members come from the
[core](lean-link-core.md#archives). Both fill in the types of
[PeLinkInput](../verification/PeLinkInput.lean). [The linker](pe-linker.md) uses
all of this.

## What a successful read means

[PeLinkReadProof](../verification/PeLinkReadProof.lean) proves, for every
object that `readObject` accepts:

- Each section with a header has that header's name, flags, alignment and size.
  Its contents are the bytes the header points to.
- Each symbol has the name, value, storage class and place of its row in the
  file's symbol table.
- Relocations refer to the same symbols as in the file. The file numbers rows
  including auxiliary records and `ObjectFile` counts only symbols, so the
  reader renumbers them.
- Every symbol, section and fallback that the object refers to exists.

An archive gives one input for each member, in order. The core proves that
members are separate parts of the file. The proofs take
`sectionAt` and `rowAt` as the meaning of a header and a row. That these, the
COMDAT groups and import records follow the COFF format is tested, not proved.

## Choices that affect later stages

- **Alignment can be absent.** LLD then uses 16 bytes and GNU ld uses 4 on i386.
  The linker has to choose, as import tables depend on their pieces staying adjacent.
- **A COMDAT section can lack its group.** GCC 13's `libstdc++.a` has `.pdata$` and
  `.eh_frame$` sections flagged as COMDAT that no symbol describes. They
  have the flag 0x1000 and no `comdat`. GCC's `.xdata$` and `.pdata$` groups
  can also have no leader, since the name after `$` ties them to their function.
- **A symbol can declare a section.** Microsoft's import libraries use
  undefined symbols of class `IMAGE_SYM_CLASS_SECTION` whose value holds
  section flags. As in LLD, each adds an empty section named by the first eight bytes.
- **Import library members in the older form are ordinary objects.** Their
  `.idata$` sections form the import tables when sorted by name.
- **A library may hold members of other kinds**, such as bitcode or MSVC `/GL`
  objects. They become `Input.other` with a reason, and the link should fail
  only if it needs one. The same file named directly is an error.
- **All `.drectve` sections are returned.** LLD obeys only the last one and GNU ld
  only the first (`ObjectFile.words`). Splitting the text into options is left to the command line reader.

Compiled resources (`.res`), DLLs used as inputs and ARM64EC
objects are rejected. An object holding only GCC's LTO data
is read as an ordinary object, so the linker has to reject it.

## Tests

`scripts/check-lean-formats.py --format pe` runs
[pe_link_read.py](../verification/pe_link_read.py). It needs Clang, LLVM's tools and the
`mingw-w64` package. It reads every different MinGW library and startup
object installed, and compares each section, relocation, symbol, COMDAT group and
import record with `llvm-readobj`. With Ubuntu 24.04's packages that is about
199,000 members, nearly all of them import library members in the older form.
Objects from Clang for all three machines, import libraries from `llvm-dlltool`,
LLD and Bald, an object with 70,000 relocations in one section and a bigobj with 66,000 sections
cover the rest. Files edited by hand check rarer forms and that damage is
rejected.

## Choosing definitions and live sections

[PeLinkResolve](../verification/PeLinkResolve.lean) and
[PeLinkLive](../verification/PeLinkLive.lean) give the
[shared core](lean-link-core.md#names-and-files) the rules of COFF. They read no
command line, and neither sets addresses.

- Files are read and members loaded [in LLD's order](lean-link-core.md#in-the-order-of-demand),
  which matters if COMDAT groups with one name differ. `/include:` names are asked for
  first. A directive's `/defaultlib:` puts the library at the end of the queue. The command
  line's come when the queue is empty, then the entry point, then alternate names in the
  order of their spelling. Windows linkers go back to earlier libraries.
- The first member that has a name in the symbol index of its library supplies it. The
  linker derives this index from the members. Libraries of `lib.exe` and `llvm-lib` have
  a second index sorted by name, and are recognized by it.
- A group that may be any copy can meet one that asks for equal sizes, as when Clang and GCC
  compile the same part of the C++ library. The sizes must then agree, where the size before
  GNU as rounds it up also counts. LLD does this for MinGW only, and `lld-link` refuses the mix.
- The leader of a COMDAT group always enters the table, so that groups are
  compared. Other symbols of a group that lost do not.
- A weak external is an offer that every real definition beats, and stands for its
  fallback. As in LLD, no library member is loaded for a name that has one, whatever
  its search type says.
- `/opt:ref` drops only COMDAT sections. An associative section goes with its
  parent, as do the `.pdata$F` and `.xdata$F` that GCC writes for a function `F`.
- `/include:` in a `.drectve` section counts. The linker reads the other directives.
- A discardable section, such as DWARF, is kept only if the caller asks, and never
  keeps the sections that it refers to.
- LLD refuses two weak externals for one name with different fallbacks, unless it links for
  MinGW. Here the first one stands.
- `newest` groups are an error.
- With a `largest` group, a file whose section loses to a later one has
  already offered the other symbols of that section. A reference to
  one is then an error.

[PeLinkFlat](../verification/PeLinkFlat.lean) goes on to place the sections, copy
them and apply relocations, without headers or loader tables. It is a test of the
core and not the start of a linker. `byte_exact` proves that input bytes
outside relocated fields reach the memory image unchanged, and `spans_apart` that
sections do not overlap. A name from a DLL is an error, since that needs a loader.

[pe_link_core.py](../verification/pe_link_core.py) runs such images in its own
memory. Objects from Clang, for MSVC and MinGW, and from MinGW GCC must
compute what the same sources compute as Linux code. The files and sections
kept must be those in LLD's map file, also for each COMDAT selection that LLD accepts.

## Writing tables

The `PeLinkTables*` modules under `verification/` write the tables that the
Windows loader reads from an image, for x64, ARM64 and i386. Their names are in the
namespace `PeLink.Tables`, because the image checkers have a `Memory` and an `Exports` too.

| Writer | Reader | Theorem |
| --- | --- | --- |
| `writeImports` | `Memory.imports` | `read_imports`, `read_import_slots` |
| `writeDelayImports` | `Memory.delayImports` | `read_delay_imports` |
| `writeExports` | `Memory.exports` | `read_exports` |
| `writeRelocations` | `Memory.relocations` | `read_relocations` |
| `writeUnwind` | `Memory.unwind` | `read_unwind` |
| `writeThunk` | `Memory.thunk` | `read_thunk` |

### What is proved

A writer takes the contents as the types in `PeLinkView.lean` and an
address. It returns pieces of bytes with their addresses, or an error. Each
theorem says that if the writer succeeded, then in any image that has those
bytes at those addresses, the reader returns exactly the same contents.
Nothing else is assumed about the image.

One theorem needs more. An ARM64 function whose row points to an unwind
record has its length in that record, so `read_unwind` assumes that the
record states the length in the row (`Unwind.Covered`).

The readers are in `PeLinkTablesRead.lean`, which imports no writer. They
follow the format, so they also read images from other linkers.

### What a writer refuses

- Import names, DLL names and exported names that contain a zero byte or a
  character above 255. Names are bytes, as in `CoreLink.spell`.
- A library whose slots are not consecutive, or that has no slots.
- Exports, base relocations or unwind rows that are out of order. The loader
  and the unwinder use binary search. `arrangeExports` sorts exports.
- Two exports with one name, and a field with two base relocations.
- An exported address inside the export directory, which the loader would
  take for the name of a function in another DLL.
- Addresses that do not fit their fields.

### Using the writers

- `importSize`, `delayImportSize` and `exportSize` give the space for a
  table before any address is known. `write_imports_size` proves this for imports.
- The caller chooses the slots. Each library's slots are followed by an empty
  one, which `writeImports` fills with zeros.
- On i386 a thunk holds an absolute address. `thunkFields` lists the base
  relocations that it needs. Each slot of a delayed import needs one on every machine.
- `writeDelayImports` takes the addresses of the stubs that call
  `__delayLoadHelper2`. It does not write their code or reserve the word for
  the module handle. The code belongs with delayed imports in the linker.
- IMAGE_REL_BASED_HIGHADJ is refused. No supported machine needs it.

### Tests

`verification/pe_link_tables.py` links DLLs and programs with LLD and Bald. It
compares what Lean reads with `llvm-readobj`, clears every table, and puts
tables written by Lean in a new section. LLVM and Lean must then read the same
contents. For unwind rows, the bytes must equal the linker's, because LLVM
finds those rows by section name.

The x64 and i386 programs run under Wine before and after. They import by name
and by number, use imported data, a forwarded export and a delayed DLL, and
throw C++ exceptions. Their DLLs all ask for one address, so Wine must apply
the base relocations. ARM64 images are only compared.
