# Writing Mach-O tables

The [Lean linker for Mach-O](macho-link.md) can write the tables that dyld,
the unwinder and the kernel use, and read each one back.

| Module | Work |
| --- | --- |
| `MachoLinkTables` | Bytes, bit fields, ULEB128 numbers, names, and changing a file in place |
| `MachoLinkTablesTrie`, `MachoLinkTablesExport` | The export trie |
| `MachoLinkTablesStubs` | Import stubs for x86-64, arm64 and arm64e |
| `MachoLinkTablesUnwind` | `__unwind_info` |
| `MachoLinkTablesUnwindPages` | The same table with any division into regular and compressed pages, as Bald writes it |
| `MachoLinkTablesChain`, `MachoLinkTablesChainProofs` | Chained fixups: the table and the pointers in the image |
| `MachoLinkTablesSign` | The ad-hoc signature, with the SHA-256 of the [runtime checker](macho-runtime.md) |

Each writer returns an error if the format has no room for something, such as
an address too far away. The theorems have no other assumption about the
contents:

- `readExports_write`: the written trie holds the same exports. Their order
  can differ.
- `readStubs_write`: each stub jumps through the slot it was made for.
- `readUnwind_write`: the rows and the end address come back. `readUnwind_table`
  says so for any division into pages.
- `readFixups_store`: after storing the pointers, reading the table and the
  image gives the same pointers, and no other byte of the image has changed.
  It assumes that the stored words lie in the file and do not overlap, which
  the function `apart` checks.
- `readSignature_write` and `sign_ok`: the signature's fields come back, and
  every page of the signed file matches its hash.

That these layouts are what Apple's tools expect, and that `sha256` is
SHA-256, is tested and not proved.

## Choices

- Pointers use format 6 (`DYLD_CHAINED_PTR_64_OFFSET`), or 12 for arm64e. The
  reader also accepts format 2, which LLD writes.
- Imports use the smallest of the three import formats that fits every
  addend. A pointer with a small addend keeps it in its own word.
- Unwind info has only regular pages, which take more space than compressed
  ones. The reader accepts both. A row's `encoding` leaves out the
  personality's number and the LSDA bit, since the table chooses them.
- The last unwind row may start at the end address, because LLD writes such
  empty rows. Two rows for one address are an error, although LLD writes them
  in some large dylibs.
- All positions in the trie have the same width, so its size is known before
  it is written.
- An absolute export holds its plain value, [as Apple's linker writes it](compatibility.md).
  LLD subtracts the address of the image, which only
  changes executables, and `llvm-objdump` adds it when printing.
- A signature is one CodeDirectory with SHA-256 hashes. `sign` uses
  pages of 4 KiB.

## Test

[The test](../verification/macho_link_tables.py) links small programs and
dylibs with LLD and Bald. What Lean reads must agree with `llvm-objdump`, the
indirect symbol table and Python's SHA-256. The test then replaces every table with
the one that Lean writes and compares again. The program with exceptions
and thread-locals also runs with the new tables in
`scripts/macho_dyld_emulator.py`. Damaged tries and changed pages must be
rejected.

`llvm-objdump` cannot list arm64e pointers, so those are compared with the
source. Up to version 22 it misreads names in the third import format, so the
test reads these itself. No Mac has run these files yet. Run the test with
`scripts/check-lean-formats.py --format macho`.
