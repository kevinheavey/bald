# Checking build IDs, debug information and link maps

`SystemLinkCompareDebugMain` checks what a finished x86-64 ELF file has besides the program: its build ID and
other notes, debug information, symbol table, section headers, separate debug file and link map.
Nothing here affects a running program. [The comparison](system-link.md#comparing-other-linkers) covers what does.

```sh
SystemLinkCompareDebugMain [--linker=bald|gnu|lld] FILE LINKER-ARGUMENTS...
```

`FILE` is what the linker made with these arguments. The inputs have to be unchanged. The Lean linker
reads them and says which of them belong in the program. It does not have to
place anything where the other linker did.

| Exit status | Message | Meaning |
| --- | --- | --- |
| 0 | A summary of what was checked | Every part agrees with the inputs |
| 1 | `wrong PART: ...` | This part of the file is wrong |
| 2 | `unsupported: ...` | The checker cannot handle the command or an input. The file may be right |

| Option | Use |
| --- | --- |
| `--linker=NAME` | The rules for archive order, build IDs, maps and leftover references. The default is `bald` |
| `--map=FILE`, `--debug-file=FILE` | Read these in place of the files that the command names |
| `--stripped=FILE` | Also check a copy of the program after `strip` or `objcopy` |
| `--dwo=FILE` | A split unit that has moved. Others are found by the path in the debug information |
| `--sha256=FILE=DIGEST` | Report a changed input as unsupported, not as a wrong link |
| `--content-id FILE`, `--tree-id FILE`, `--crc FILE` | Print only this digest |

## What is checked

1. **Places.** Symbols and debug information say where each input section is. This counts only if the section's contents are there,
   no two sections overlap, and calls between them lead to the same places.
2. **Debug sections.** Each is the inputs' sections in order. Bald as LLD has an order of its own, which the addresses of the code show. Every byte is an input byte or part of a relocated field, and each field
   holds the place of its target. Merged strings can have any order, but none may be missing or new. By `Joined.byte_exact`
   this covers every byte outside the fields. Only sections that the program lacks may have a tombstone.
3. **What the debug information says.** Units cover their functions, their ranges are code, `.debug_aranges` agrees with them,
   and each function has the name and size of a symbol at its address. This also reads split units.
   It finds inputs that were already wrong.
4. **Symbols.** Every row is a definition of the inputs or a name that linkers define, and none is missing.
5. **Section headers, their names and unused space.**
6. **Build ID.** Bald's is computed again.
   Those of GNU ld and LLD need the right length only, since their hashes are their own. Without a style, LLD 18 writes 8 bytes and LLD 23 writes 20.
   Other notes, such as those of Firefox and Crashpad, are compared with the inputs.
7. **Separate debug file.** The program names it with its checksum. Its headers mirror the program, and
   both files together pass all of the other checks. The build ID is that of the file before the split.
8. **Link map.** Each row says what is in the file, and no section or name is missing. Both the GNU and the LLD format work.

## Compressed debug information

For a finished program, [`LinkFinish.expand`](../verification/LinkFinishDebug.lean) reads each input and output
section independently. It restores the original alignment and contents before placement, relocation, string
and DWARF checks. An uncompressed section and a compressed one can agree. The checker does not require
a particular encoding or compression ratio.

- ELF `SHF_COMPRESSED` kind 1 and GNU `.zdebug_*` use [`LinkZlib`](../verification/LinkZlib.lean).
- Kind 2 uses [`LinkZstd`](../verification/LinkZstd.lean), a Lean reader for one Zstandard frame.
  It reads raw, run-length and compressed blocks, including Huffman literal streams, FSE sequence tables
  and reuse across blocks. It checks the advertised frame size when present, limits copies by the window,
  block and remaining ELF size, and requires the last block to end at the section boundary.
  `LinkZstd.inflate_size` proves that a successful result has exactly the ELF size.

A dictionary ID or content checksum is unsupported (status 2). Bad framing, invalid references and size
mismatches in the output are wrong (status 1). An unreadable input prevents a comparison (status 2).
The checker uses no external decompressor. The Lean linker still cannot write zstd.

## Objects from `-r`

With `-r` in the command, the file is an object, and the check is another one: a later link has to find in it
what it would find in the inputs. `Report.held` states this for the bytes of every section whose constants are not merged.

1. **Choice of inputs.** The archive members are those that this linker takes. GNU ld and LLD each have
   their own search here, because its order shows in the file. LLD can go back to an earlier archive.
2. **Section contents.** Each section is the inputs' sections with only padding between them. LLD merges equal strings,
   GNU ld does not, and both are accepted. Bald as LLD puts members in an order of its own, so its sections can
   have any order. Which of two weak definitions counts still follows LLD.
3. **Relocations.** Every record has the type, place and target of one input record, and none is extra. Two names of one
   address are different targets. The order of records and the numbers of symbols have no meaning.
4. **Unwind records.** Linkers share and pad common records, so each function's record is compared on its own.
5. **Symbols, groups, notes and headers.** One copy of each group stays. The names that only a dropped copy defined are gone (GNU ld)
   or undefined (LLD). The stack note follows the linker too: without one in every input, GNU ld asks for an executable stack.

`-S`, `-x` and `-X` work. `-r` with `--strip-all`, `--gc-sections`, `--icf`, `-shared`, `-pie`, a build ID or a map is unsupported.

## Records of `--emit-relocs`

A tool that moves code reads these, so each has to say where a field is and what it stands for.

1. Every relocation of an input section in the program or its debug information needs one record at its new place,
   with the same type and target. None may be extra or repeated. Two names of one address are different targets.
   A nameless target is a place, whichever local symbol or section the record counts from.
2. If the linker rewrote an instruction, the record can keep the old type or describe the new instruction. The call
   after a thread-local access can go away with it.
3. The bytes at that place have to be what the record says. In a program that can be anywhere, the record of
   the dynamic linker has to agree.
4. Records of the unwind table are found by the function's address, since linkers share its common parts.
   A frame description whose initial location names a discarded COMDAT section through its local section
   symbol belongs to that copy. It cannot claim the winning function's relocation. The winning description
   still needs its own record, and a second record for the same field is an error.

Some of LLD's habits are accepted from LLD only. It repeats the records of a shared part, gives those of an unused one the start of the
table, writes a record without a target for a section that `--gc-sections` drops, and with this option keeps no records of the unwind table.
GNU ld leaves empty records of type 0. With `--emit-relocs`, GNU ld 2.44 can also keep an empty
`.note.GNU-stack` marker at the end address of the preceding allocated section. Intervening retained
relocation tables do not advance that address. The marker must have no flags and occupy no bytes.

### Stripping while keeping records

For a final link with `--emit-relocs --strip-all` (`-q -s`), GNU ld and Bald as `ld.bfd` can keep a reduced
static symbol table. Section symbols must give the addresses of their sections. Every other name must pass
the usual definition checks and be used by a matched record. Unreferenced input names can disappear.
A record for a global still needs that name, even when two names have the same address. Debug sections
are stripped. LLD 23 and Bald as `ld.lld` refuse the option pair, so the checker reports LLD mode as unsupported.

Before comparing records, the checker needs places for all nonempty, live, ordinary input sections and
for the definitions targeted by their relocations. Surviving symbols and direct references can give
these places. A unique allocated output section of the same name, type and size can also give a whole
section's address. The same checks of contents, disjointness and references apply. With no symbol table,
an unplaced contribution in a combined section, or a target without an independently placed definition,
the result is unsupported. The records cannot supply the missing evidence. Once the places are known,
missing, repeated or changed records are wrong. The separate check of `-r` still refuses `--strip-all`.

The Lean linker itself writes no records for the unwind table, and the checker reports that as wrong.

## Link-time optimization

The checkers read native objects only. For a program with link-time optimization, let the compiler save its objects, and
give them in place of the bitcode, without the options of the compiler's plugin. The rest is a plain link.

| Compiler | Linker option | Objects | Position in the command |
| --- | --- | --- | --- |
| Clang | `--save-temps`, or `-plugin-opt=save-temps` for GNU ld | `OUT.lto.*` | In place of the bitcode. For LLD, behind all other inputs |
| GCC | `-save-temps`, for GCC itself | `OUT.ltrans*.ltrans.o`, then `*.debug.temp.o` with `-g` | In place of the bitcode |

[`system_link_compare_lto.py`](../verification/system_link_compare_lto.py) does this for GCC, full LTO and ThinLTO with
GNU ld, LLD and Bald, with and without an archive. `LinkReferenceCompare` and `SystemLinkCompareDebugMain` accept every program.
Both have to reject a changed instruction, and `LinkReferenceCompare` the objects or the program of another link.

This trusts the saved objects. [`bald-validate-lto`](../crates/bald-validate-lto/README.md) checks that the linker told
the compiler the right definitions to use.

## Folded functions

With `--icf`, equal functions and constants can share an address. The Lean linker plans without folding, so that any
choice of the other linker can be right, and these rules change:

- Sections may share an address if nothing writes to them, they have one size, and each has its own contents there. This
  includes its references, so two functions that call different ones cannot share. Whether the program can compare their
  addresses is up to [the comparison](system-link.md#comparing-other-linkers).
- Every name stays in the symbol table. Only Bald as GNU ld drops local ones, except for those of one of the functions.
- Debug information can call a folded function gone, except in line tables, as LLD does. One at each address has to stay.
- Only one of the functions has records of `--emit-relocs`, and they name what that function names. LLD also keeps the records of
  the unwind records that it drops, at the start of the table.
- The map can list one of them.

## What is not checked

- Program headers and `.eh_frame`, which [streams 68 to 70](lean-linker-roadmap.md) check.
- Line programs, types and location lists, beyond their bytes and relocated fields. The compiler wrote those.
- The spelling of C++ and Rust names in a map, which are compared by address.
- Lines of a GNU ld map about its linker script, and rows for empty sections.
- `--gdb-index`, 64-bit DWARF and compression outside the formats above, which are unsupported.
- The Lean linker's own files. [Its writer](link-output.md) has theorems about these parts.

## Tests

Run the compression cases alone with `--only compression` in the script below. GCC, GNU ld, LLD and objcopy
produce plain and compressed copies of the same DWARF, plus a section spanning multiple zstd blocks.
The test changes the DWARF version or the last byte of the large section before recompression,
damages frame headers and lengths, and compares both forms of zlib on either side.

With GNU ld 2.44 and LLD 23.1.5 the checker accepted nine files, rejected seven damaged outputs
and reported three unsupported cases (dictionary ID, checksum and broken input). The plain GNU
program and the two zstd programs each had 48 relocated fields in seven debug sections, two string
tables and three functions.

[`system_link_compare_debug.py`](../verification/system_link_compare_debug.py) links C and C++ programs from GCC and Clang
with GNU ld, LLD and Bald, as PIE, fixed and static programs, and accepts them all. For `-r`, it adds 60 random
projects with archives, and a program with all that it needs from `libc.a`. For `--emit-relocs`, it links libraries and C++ programs too, and changes the first and last byte of
each field of every record. It then damages files in every way that the
tests of the [removed Rust validator](translation-validation.md) did, and changes every seventh byte of a small
program outside its loaded headers, padding and unwind table, every bit of its section headers, and every fifth byte of small
objects from `-r`. Each one has to fail with status 1. Three changes to section headers do no harm, and `harmless` in the test skips them:
an alignment of 0 instead of 1, the name, place or write permission of an empty section, and a size that differs by zeros at the end.
`scripts/check-relr-proof.sh --dynamic` runs it and the test of link-time optimization, which needs a Bald with the `lto` feature.
