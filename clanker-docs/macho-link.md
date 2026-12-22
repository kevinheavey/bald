# Lean linker for Mach-O

Streams 26 to 31, 34 and 44 to 47 of the [roadmap](lean-linker-roadmap.md) build this
linker. So far it can read its inputs, [apply
relocations](macho-link-relocations.md) and [write its tables](macho-tables.md). [Mach-O programs](macho-programs.md) describes the
programs it will be tested on.

## Reading files

`readFile` in `verification/MachoLinkRead.lean` decides by contents what a
file is. The types are in `MachoLinkInput.lean`.

| Module | Reads |
| --- | --- |
| `MachoLinkReadCommands` | Header, load commands, sections, symbol rows and universal files |
| `MachoLinkReadObject` | Relocatable objects |
| `MachoLinkReadAtoms` | The atoms of each section |
| `MachoLinkReadDylib` | Dylibs, by export trie or symbol table |
| `MachoLinkReadYaml` | The YAML that stubs use, and JSON |
| `MachoLinkReadTbd` | `.tbd` stubs, versions 1 to 5 |

It reads 64-bit files for x86-64, arm64 and arm64e. These are errors:
32-bit files, x86_64h, LTO bitcode, thin archives, scattered relocations and
load commands that objects do not normally have. An archive is
returned as bytes, for the core's archive reader to split.

Two theorems say what later stages may assume:

- `ObjectFile.read_wellFormed`: every relocated field is inside stored contents,
  what it refers to exists, and every defined symbol is inside its section.
- `divide_tiles`: the atoms of a section follow each other from its start
  to its end, so each byte is in exactly one.

### Choices that later stages depend on

- **Meaning comes later.** Relocation codes, section types, `n_desc` bits and `$ld$`
  names are kept as found. ADDEND and SUBTRACTOR records are folded into
  the record after them. Debugging stabs are dropped and references renumbered.
- **Indirect symbols become fixups.** A pointer named only by
  the indirect symbol table gets an UNSIGNED fixup. A lazy pointer loses its
  initial contents, which would otherwise look like an addend.
- **Common symbols without an alignment** say zero. The linker has to choose one
  from the size. ld64 and Bald round the size up to a power of two, up to 2^15.
- **Atoms.** Symbols without N_ALT_ENTRY divide a section if the object has
  MH_SUBSECTIONS_VIA_SYMBOLS. Strings, literals, literal pointers, `__cfstring`,
  `__compact_unwind` and `__eh_frame` are always divided by record, as in ld64.lld. An
  atom must keep its address modulo the section's alignment. A symbol at the
  end of a section belongs to the last atom.
- **Architectures of a stub.** arm64 and arm64e can use each other's names, and
  x86-64 those of x86_64h, even if the stub lists both. LLD and Bald do this too, so a
  name that only the arm64e part of a library has can still be missing at run time.
- **Platforms.** An entry must be for the requested platform. The exceptions
  are `libsystem_kernel`, `libsystem_platform` and `libsystem_pthread`, which
  ld64.lld also exempts. Versions 1 to 3 do not name simulators, so x86-64
  with an iOS, tvOS or watchOS platform means the simulator.
- **Inlined libraries.** `Library.readStub` returns the main library first, then
  every other one in the stub for that target. Whether a program can see
  their names depends on `reexports`, which the resolver has to follow.

### Tests

`macho_link_read.py` compares every fact with `llvm-readobj` for Clang's C, C++
and Objective-C, an assembly file for the unusual cases, all objects in Rust's
standard libraries and the output of `bald -r`. It works out the atoms on its own.
Dylibs from LLD and Bald are compared with `llvm-objdump --exports-trie`, and
stubs with `llvm-nm` and with what both linkers accept. Damaged
files must give an error and never a panic. It needs the Rust targets
`aarch64-apple-darwin` and `x86_64-apple-darwin`:

```sh
scripts/check-lean-formats.py --format macho
```

On 2026-12-22 the macOS SDK's `libSystem.tbd`, as shipped in Zig, was also
compared by hand. All 40 libraries agreed for three architectures, except that
`llvm-nm` also lists names that are only for Mac Catalyst. LLVM 22 rejects the file
until its `arm64e.x1` targets are removed.
