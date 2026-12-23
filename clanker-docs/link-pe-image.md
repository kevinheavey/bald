# Checking PE files in Lean

The planned [Lean linker for PE/COFF](lean-linker-roadmap.md#pecoff-streams-14-to-19)
has to check what it writes. This checker takes finished x64, ARM64 and i386
images from any linker. [Another document](link-pe.md) covers reading the inputs.

## The image checker

`inspect` in [`PeLinkImageCheck`](../verification/PeLinkImageCheck.lean)
takes the bytes of an `.exe` or `.dll`. It returns a `View` of what the
Windows loader finds, with a proof of `Sound`, or the reason for refusing the file.
It never sees the linker's inputs or data.

| Module | Work |
| --- | --- |
| `PeLinkImage` | Headers, sections, directories, and `Mapped`: the image as mapped |
| `PeLinkImageImport` | Import tables, for startup and delayed DLLs |
| `PeLinkImageExport` | The export directory |
| `PeLinkImageReloc` | Base relocations |
| `PeLinkImageCheck` | `Sound` and `inspect` |
| `PeLinkImageProofs` | What `Sound` means for a program |
| `PeLinkImageRuntime` | `examine`, which also checks the [runtime tables](pe-runtime.md) |
| `PeLinkImageReplay` | A command that prints the view of each file as JSON |

Tables are read from `Mapped` at their addresses, never from file positions.
Readers of further tables can use `Mapped.text` for names and `rows` for arrays.
Both return their result with a proof of what the bytes say.

These follow from `Sound` for every accepted file:

- `view_unique`: the bytes allow only one view, so the specification leaves
  no field of the view open.
- `sections_apart`: sections do not overlap in memory.
- `rebase_exact`: wherever the image is loaded, each relocated pointer holds its
  stored value plus the distance moved, once.
- `import_exact`: each startup slot receives the import that its lookup entry
  names. `untouched`: the loader changes nothing else.
- `export_exact`: the loader's binary search for an exported name ends at
  that name's row, which leads to the export's target.

`inspect` checks only that the directories for exceptions, thread-local storage, load
configuration and resources lie in one section. `examine` checks their
[contents](pe-runtime.md) too and fills in `unwind` and `tls`. Those checks read another form of
the image's memory, `View.memory`. `number_agrees` and `loaded_agrees` prove that it
holds the same numbers, before and after loading.

## Where it is stricter than Windows

It accepts what linkers should write, which is less than what Windows loads.

- A checksum must be right or zero. Windows checks it only for drivers and some system DLLs.
  Wine's DLLs fail this, because Wine marks them after linking.
- Imports must not be bound ahead of time, and reserved fields must be zero.
- Sections must be aligned to at least 4096 bytes. Drivers linked with a smaller
  `/align` are refused.
- Delayed slots must be writable, point to code and be rebased.

It cannot tell that a well-formed value is the wrong one, such as an entry point in
the middle of a function. That needs the inputs, which [another checker](pe-link-meaning.md) reads.

## Tests

[`pe_link_image.py`](../verification/pe_link_image.py) links DLLs and programs for the
three machines with LLD and Bald. They have imports by name and ordinal, delayed imports,
forwarded, unnamed and data exports, and relocations on several pages. It compares
each view with `llvm-readobj`. Then it damages the files in
chosen ways, checking the reason given, and changes every byte of the headers and
tables in turn. Each change must be refused or show in the view, except in
the fields that `ignored` lists.

```sh
scripts/check-lean-formats.py --format pe
```

On 2026-12-22 the checker also accepted all 1511 of Wine 9's PE files for x64 and i386,
with their checksums cleared, and MinGW C and C++ programs from GNU ld, LLD and Bald.
No fault in Bald's images was found.

[Long histories of incremental links](pe-relink-histories.md) also ran with the checker.
