# What a link takes from a shared library

A program holds none of a shared library's code or data. If a library changes and its interface does not,
a clean link gives the same output as before. Since December 2026 an ELF relink knows this
(`bald-dso-interface` and the three crates named after it). This says what the interface is, and why a
relink may rely on it. Everything here was read in the code, not taken from a specification.

## The rule

The interface is a 128-bit hash (XXH3) of the library. It is a list of what does **not** count: each
other field, tag, symbol and section is hashed, also those that no code reads today. So a new reader, or a new kind of
section, costs a full link and never gives a stale program.

| Left out | Why no output can depend on it |
| --- | --- |
| Places: `e_entry`, `e_phoff`, `e_shoff`, offsets, addresses and sizes in section and program headers | The parser only follows them. A definition's place in RELRO is hashed with the definition |
| Loaded `PROGBITS`, `NOBITS`, initializer arrays, relocations, and `.eh_frame` as `X86_64_UNWIND`: contents, names, number and places among the sections | Nothing reads the contents or the names. A definition brings its section's type, flags and alignment, and whether any section is thread-local is hashed. The room that Bald leaves for patches in a library comes and goes with these. `.gnu.warning.*` is hashed whatever its type, and so is a section with an unknown flag |
| `PT_LOAD` and `PT_NULL` | Nothing reads them |
| `.symtab` with its strings and the number of its local symbols, `.shstrtab`, `.debug_*`, `.zdebug_*`, `.comment`, `.gnu_debuglink`, `.gnu_debugdata`, `.gdb_index`, the debug sections also when `-gz` compressed them | Nothing reads them |
| The bytes of a GNU build ID, not its length | Nothing reads a library's build ID |
| Values of the dynamic tags that hold addresses, sizes or counts of the library's own tables (`DT_STRTAB`, `DT_RELASZ`, `DT_INIT`, ...) | The parser finds tables by section headers. The tags count, in order |
| Value and size of local dynamic symbols | The parser starts at `sh_info` |
| The address of a definition | Replaced by the facts below |
| The size of a function, and a symbol's alignment beyond its section's | Only if the link says that nothing read them. See below |

A definition's address is used in these ways, and each has a stand-in in the hash:

| Use | Stand-in |
| --- | --- |
| Alignment of a copy or COMMON, trailing zeros up to the section's alignment (`SharedObject::copy_alignment`) | That number |
| Whether a copy goes to RELRO | Whether the address is in `PT_GNU_RELRO`, beside the section's flags |
| Which names share a location: copies, exported aliases, weak and strong pairs, `foo` and `foo@V` | The first symbol with that address, and the first with that address and section, since some comparisons leave out the section. Functions take part |
| Thumb code on ARM | Bit 0 |
| `SHN_ABS`, `SHN_COMMON` and other reserved sections, TLS, undefined symbols | The whole value and size |

**No hash** exists, and the link is full, for a file that is not a shared object of the usual form: no section headers, long
section indices, tables out of bounds or out of line, more or fewer than one `.dynsym`, `.dynamic` and
`PT_DYNAMIC`, a dynamic segment that is not the dynamic section, sections that overlap, part of a table's
entry, a version or hash table that is not aligned, an unused section header with contents, strings of a
table that counts in a section that does not, a definition in no section.

## What that covers

| A link reads | For |
| --- | --- |
| Class, byte order, machine, `e_flags`, OSABI | The target, `-l` search, the output's flags and OSABI |
| `DT_SONAME` | `DT_NEEDED` and version needs, two inputs that are one library, warnings of conflicts |
| `DT_NEEDED`, `DT_RUNPATH`, `DT_RPATH` | Which other libraries are searched (GNU), whether LLD checks undefined symbols |
| `DT_AUDIT`, `DT_FLAGS_1` | `DT_DEPAUDIT`, refusing a PIE |
| Definitions: name, order, binding, type, visibility, `st_other`, version | Binding, `--as-needed`, archive extraction, `--gc-sections` roots and exports, PLT or copy, protected symbols, IFUNCs, `-y`, `--cref`, map files |
| References: name, order, binding, type, version and its file | Exports of the program, extraction, undefined-symbol checks |
| `.gnu.hash` | Lookup. A table that misses a name hides it |
| Flags, type and alignment of a definition's section | Copies, COMMON symbols, whether the library has TLS |
| Notes and `PT_GNU_PROPERTY`, `.gnu.attributes`, `.gnu.warning.*` | AArch64 GCS and pointer authentication, PowerPC float ABI, warnings |

A library that a link finds through another's `DT_NEEDED` is an input like any other and has its own hash.
A build ID hashes the output, not the inputs. Dependency files and `--trace` name files only.

**Sizes of functions.** An import is written with size 0, so an edit that makes a function longer changes
nothing in most programs. The size is read for a SIZE relocation, for a COMMON symbol of that name, for a
definition of the program without a size of its own, and for a symbol that a script or `--defsym`
replaces. How far a symbol is aligned beyond its section is only read for a warning about a COMMON symbol. After its layout a link
says whether any of these can apply (`bald-dso-interface-reads`); if it says yes, or the machine is not
x86-64, AArch64 or RISC-V 64, the hash covers both. A patch cannot bring in such a use later: it refuses
an object with a COMMON symbol, the first SIZE relocation, an export that loses its size
(`check_size` in `bald-elf-replace-dynsym`), and a new export of a name that a library defines.

## How a relink uses it

1. The link that writes a cache hashes each library of the build from the bytes that it read, and checks
   that the file is still that one. The hash is a reserved record among the cache's missing paths
   (`bald-dso-interface-record`). The cache's magic is `BALDHCG` since then.
2. The next link looks at these libraries before anything else (`bald-dso-interface-relink`). If a
   file is another one now, it is read while it stands still, and hashed. If the hash is the recorded one,
   the library's note in the cache gets the new size, times and content hash.
3. Then the usual checks run, and find an input that did not change.

The second step does not decide anything. It makes the cache say something else that is true: its
output is also that of a link with the new library. So a link that is stopped right after, or
that is full for another reason, does no harm, and the checks that are
[proved](link-cache.md) did not have to change. Notes that are written in part do not match their
checksum, which leads to a full link. A library that is replaced after it was read has other times than the ones noted.

The output gets a new modification time, as after any relink that finds nothing to do. Make and Ninja then find it newer than
the library.

There is no hash, and a changed library means a full link as before, where

- the output is relocatable, or `--just-symbols`, `-b binary`, `--reproduce` or an option that reports on
  inputs is used,
- an LTO plugin read the inputs,
- the library is the system's (`/usr`, `/lib`, `/nix/store`, `/gnu/store`). Those change with the system, not
  with an edit, and hashing them did not seem worth its cost.

32-bit and big-endian libraries are hashed as they are in the file, before Bald rewrites them.

A program with many inputs can have a small cache only for links that change nothing (`.null`). It is
not amended, so there a changed library still means a full link.

`crates/bald/tests/incremental_elf/shared_library_interfaces.rs` changes one property after another and compares each relink with a clean
link. `scripts/fuzz-shared-library-relinks.py` does so with random edits, damaged files and libraries that are replaced
while links run.

## Other formats

Looked at in December 2026, and left as they are:

| Format | A library changes, its interface does not | |
| --- | --- | --- |
| Mach-O dylib | Already patched, also when other inputs change (`bald-macho-dylib-interface`) | A universal dylib is not. It would be a small addition if somebody needs it |
| Mach-O `.tbd` | Links in full | The file is only the interface, so a change without one is rare |
| PE import library | Unchanged | GNU ld, LLD, dlltool and Bald write the same bytes again. With `/INCREMENTAL` or MSVC this was not checked |
| PE DLL as an input (GNU driver) | Links in full | Could be done by the same rule: the export table is all that counts. MinGW builds usually use import libraries |
| Wasm shared library | Links in full | Could be done by the same rule: the `dylink.0`, import and export sections. Few use them |
