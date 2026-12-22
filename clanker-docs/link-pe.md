# Reading PE/COFF inputs in Lean

[PeLinkRead](../verification/PeLinkRead.lean) reads one COFF object or short
import record for x64, ARM64 or i386.
[PeLinkReadArchive](../verification/PeLinkReadArchive.lean) reads a file named
on a command line, which may be a library. Both fill in the types of
[PeLinkInput](../verification/PeLinkInput.lean). The linker itself is planned in the
[roadmap](lean-linker-roadmap.md#pecoff-streams-14-to-19).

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

An archive gives one input for each member, in order. The proofs take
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
- **All `.drectve` sections are returned.** LLD obeys only the last one, while GNU ld
  reads them all. Splitting the text into options is left to the command line reader.

Thin archives, compiled resources (`.res`), DLLs used as inputs and ARM64EC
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
