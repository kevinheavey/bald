# Checking a finished Mach-O image

[`MachoLinkImage.check`](../verification/MachoLinkImage.lean) reads a linked
arm64, arm64e or x86-64 executable, dylib or bundle from its bytes alone.
It returns a `View` of what dyld finds there, or says what is wrong.
`check_sound` proves that an accepted image satisfies `Facts`, whichever
linker wrote it.

The command runs [`checkFile`](../verification/MachoLinkImageFile.lean).
It returns one view for a thin image. For a universal file it checks
[the layout](../verification/MachoLinkImageFat.lean) before extracting
any images. `Fat.Layout.slices` proves that the resulting bytes and CPU
tags are exactly those of [`Read.slices`](../verification/MachoLinkReadCommands.lean).
`checkFile_sound` proves that every entry has
a corresponding view in table order, with matching architecture, CPU type
and full subtype, and satisfies the same `Facts`. An empty table or an
unsupported slice fails the whole check. `--dump` prints the accepted
views in order, each starting with an `image` row.

```sh
scripts/check-lean-formats.py --format macho  # every Mach-O module and test

export LEAN_PATH=$(mktemp -d)
(cd verification && python3 ../scripts/compile-lean.py --deps --exe MachoLinkImageMain MachoLinkImageProofs)
"$LEAN_PATH/MachoLinkImageMain" a.out         # silent if it is accepted
"$LEAN_PATH/MachoLinkImageMain" --dump a.out  # also print the view
```

| Module | Work |
| --- | --- |
| `MachoLinkView` | What an image says |
| `MachoLinkImageBytes` | Strings, LEB128 numbers and bit fields |
| `MachoLinkImageHeader` | The Mach header and load commands |
| `MachoLinkImageChain` | Chained fixups, in pointer formats 1, 2, 6, 9 and 12 and import formats 1 to 3 |
| `MachoLinkImageOpcode` | Rebase and binding opcodes, for older systems |
| `MachoLinkImageTrie` | The export trie |
| `MachoLinkImageSymbols` | The symbol table and the indirect symbol table |
| `MachoLinkImage` | `Facts` and the thin check |
| `MachoLinkImageFat` | FAT32 and FAT64 table entries and byte ranges |
| `MachoLinkImageFile` | Thin and universal files |

## What an accepted image means

For a universal file, `checkFile_sound` gives a `Fat.Layout` with one row
per declared entry, in order. The reader recognizes big-endian FAT32 and
FAT64 with fewer than 43 entries. The table must be nonempty and fit in
the file. Each nonempty slice starts at or beyond the table end, at a
multiple of 2 raised to its recorded alignment exponent. The exponent
is at most 15, as in LLVM, and the FAT64 reserved field must be zero.
Offsets and sizes add as natural numbers. Every end is within the file,
and every pair of half-open ranges is disjoint, even out of order.
`Fat.Valid.entry_size` proves that extraction preserves the declared size.
For any byte within that size, `Fat.Layout.byte_exact` gives its value in
the original file and proves that only this row contains its position.

[`Facts`](../verification/MachoLinkImage.lean) has one clause for each
property, with its reason. In short:

- Segments, sections and tables do not overlap, start where the system can
  map them and agree about the file. `__LINKEDIT` holds the tables and ends
  the file.
- The entry point, initializers and initializer slots lead to code.
- Each pointer that dyld fills in has its own eight stored bytes in a
  writable segment and names a loaded library. Older images can fill one
  place at several stages: at load, when weak definitions are merged, and at
  the first call.
- Slots and stubs hold what the indirect symbol table says. A stub's machine
  code jumps through its symbol's slot, with a signature only if the slot has
  one. Stubs that Bald leaves for later incremental links are empty. A lazy
  pointer starts at the helper that asks for that pointer.
- The symbol table, the export trie and the fixups agree about names,
  addresses, libraries and which names are weak or optional. A program may
  leave out exports that `rustc` named, as Bald does. The check cannot tell
  whether such an export was wanted.
- A program that dyld cannot move, linked with `-no_pie`, stores its final
  pointers and tells dyld nothing about them. Any other image needs a fixup
  for each. A static program, which has no dyld, may also leave out the
  indirect symbol table.
- The header flags mention the weak definitions, thread-locals and
  re-exports that dyld looks for only when they are set.

[`MachoLinkImageProofs`](../verification/MachoLinkImageProofs.lean) derives
what a running program sees, for any load address and any answer from other
images:

- `pointer_exact`: each pointer holds the value that dyld must give it, in
  whatever order the pointers are filled in and lazy calls are made.
- `byte_exact`, `section_exact` and `zero_exact`: every other byte is as in
  the file, stored sections are where their headers say, and zero-filled
  sections are zero, even on a page that the file stores.
- `lookup_exact`: dyld's search of the export trie finds a name if and only
  if the view exports it, with the same meaning.
- `follow_exact`, in [`MachoLinkImageChainProofs`](../verification/MachoLinkImageChainProofs.lean):
  the reader accepts a page exactly when it holds a chain, and returns that chain.

The meaning of each encoding is part of the specification, not a result. The
test compares it with LLVM's tools.

## What it does not say

- An image alone does not show that a fixup is missing from ordinary data,
  or that a call goes to the function the source meant. That needs the
  inputs, and belongs to the linker's own check.
- [Another check](macho-runtime.md) reads unwind records, function starts and
  the code signature. Here these are only tables with a place. Thread-local
  descriptors are only pointers.
- 32-bit images, `MH_PRELOAD`, encrypted images,
  `dylib_use_command` and threaded binding opcodes are errors. So are load
  commands that the reader does not know.
- The check rejects programs without an unmapped first page, which macOS does
  not start. `-pagezero_size` can make one.

## Tests

[The test](../verification/macho_link_image.py) links C and C++ programs,
dylibs and bundles for macOS 10.13, 11 and 14 with `ld64.lld` and Bald. The
checker must accept each one and read the same sections, symbols, pointers
and exports as `llvm-readobj` and `llvm-objdump`. Then it damages images in
one way at a time, and each has to fail with the right error. It rewrites
some tables by hand to cover signed pointers, re-exports and resolvers,
which the C programs do not produce.

For both FAT widths, the test compares `llvm-lipo` output with the original
thin views, then packs the images together and reverses the table order.
Mutations include one-byte overlaps, repeated ranges in nonadjacent rows,
truncation, maximum-width offsets and sizes, and invalid alignments.

LLVM 18 reads the names in import format 3 from the wrong field, and does not
read arm64e chains. The test checks those without it.

[Long histories of incremental links](macho-relink-histories.md) also ran with the checker.
