# The shared core of the Lean linkers

The `CoreLink*` modules hold what the linkers for every format need. The
[ELF system linker](system-link.md) was their first user. They never mention
a format, and `scripts/check-lean-formats.py --imports` checks what they import.

| Module | Work | Main theorems |
| --- | --- | --- |
| [`CoreLink`](../verification/CoreLink.lean) | Errors, byte fields, names and the types that formats share | `plain_spell`: a name keeps every byte |
| [`CoreLinkDisk`](../verification/CoreLinkDisk.lean) | File access, in IO or on a fixed set of files | |
| [`CoreLinkArchive`](../verification/CoreLinkArchive.lean) | Archive files | `read_exact`: members are parts of the file that share no bytes |

`CoreLinkReplay` runs these parts by themselves. The tests named
`verification/core_link_*.py` compare it with the usual tools.

## Names

A name is a `String` with one character for each byte. Text from a command
line or a script is UTF-8, so convert it with `named` before comparing it with
a name from an object. Only paths and messages turn names back into text.

## Archives

`Archive.read` takes regular and thin archives with GNU, BSD and COFF names.
`Archive.load` also reads the files that a thin archive names. The symbol index
is skipped, as in LLD's ELF linker. A linker reads the members' own symbols.

- GNU names end with `/`. Longer ones are positions in the `//` member, where
  a name ends with `/` and a newline.
- COFF names in that member end with NUL instead.
- BSD names have no terminator. Longer ones precede the contents of the member,
  padded with NULs. Darwin's `ar` pads contents too, and that padding stays.
- Thin archives inside thin archives, which GNU `ar` writes as `/POSITION:OFFSET`,
  are an error.
