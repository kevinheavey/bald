# The Lean linker for Mach-O

`MachoLinkMain` links arm64 programs, dylibs and bundles from the command that `clang`
passes to `ld` or `ld64.lld`. It joins the [readers](macho-link.md),
the [relocations](macho-link-relocations.md), the [table writers](macho-tables.md) and the
checkers of [images](macho-image-check.md) and [runtime tables](macho-runtime.md).

```sh
cd verification
export LEAN_PATH=$(mktemp -d)
python3 ../scripts/compile-lean.py MachoLinkMain --deps --exe MachoLinkMain
python3 macho_link_programs.py --only '^c-' --arch arm64 --linkers lean \
  --linker "lean=$LEAN_PATH/MachoLinkMain"
```

Run the last command where `clang` is the system's. Lean's own Clang has no headers.

## From a command to a file

| Module | Step |
| --- | --- |
| `MachoLinkOptions` | Read the command line, export lists and the options inside objects |
| `MachoLinkObjc` | Make an object with what the linker adds for [Objective-C](#objective-c) |
| `MachoLinkFrames` | Give every address in `__eh_frame` a relocation, and read [its records](#unwind-records) |
| `MachoLinkInputs` | Find and read files, choose archive members, and repeat while objects ask for more libraries |
| `MachoLinkResolve` | Choose one definition for each name |
| `MachoLinkLive` | Divide sections into pieces and find those that something needs |
| `MachoLinkPlan` | Decide which symbols need a stub, a GOT cell or an import. Report undefined ones |
| `MachoLinkLayout` | Give every piece an address |
| `MachoLinkOutput` | Work out what the file has to say: relocated fields, dyld's pointers, symbols, exports and unwind rows |
| `MachoLinkWrite` | Encode it |
| `MachoLinkAudit`, `MachoLinkObjcAudit` | Read the finished bytes back and compare them with `MachoLinkOutput` |

## What a successful link means

`Output.link` returns bytes only if they pass the audit. `link_sound` proves
that they then satisfy `Sound`. No proof assumes that the writer is right.
`Sound` includes everything that the two checkers establish for any image, and:

- The file has the kind, entry point, libraries, run paths, sections and flags that the command asks for.
- Each chosen definition is a global definition of that name in its object.
- The image contains exactly the pieces that something needs. Each is in the
  right section, aligned, and apart from the others.
- Bytes between relocated fields are those of the input. Other storage is zero.
- dyld fills in exactly the pointers that the relocations and cells ask for.
  Other fields hold their numbers, and no two fields share a byte.
- The symbol table, export trie, function starts and unwind table match the inputs.
- Each selector stub passes on its own selector, and the image has one record of its compilers.

`MachoLinkProofs` and `MachoLinkObjcProofs` say what follows for a running program. Memory there is what
`Loader.memory` describes, for any slide and any choices of dyld:

| Theorem | Statement |
| --- | --- |
| `field_exact` | Each relocated field holds the value of its [formula](macho-link-relocations.md), as an operand, a number or a pointer |
| `cell_exact`, `stub_exact` | A GOT cell holds its symbol's address, and a stub jumps to the address in its symbol's cell |
| `byte_exact`, `pieces_apart` | Other input bytes arrive in memory unchanged |
| `live_exact` | A piece is in the image if and only if a chain of references leads to it from a root |
| `unwind_exact` | From every address in a function, the unwinder finds its record. If that is in `__eh_frame`, it runs the input's program |
| `message_exact` | A call of `_objc_msgSend$NAME` loads a reference that holds the address of the string `NAME`, and jumps to `_objc_msgSend` |

`target` is the address of a symbol. For a weak definition that is
exported, it is the one that dyld chooses for all images.

The proofs do not cover the command line. That the options mean what `ld` documents, that the
right files were found and that resolution follows LLD's
[order](lean-link-core.md#in-the-order-of-demand) is only tested.

## Objective-C

The runtime finds classes, categories and selectors through sections that the compiler writes,
and most of them are data like any other. The linker does four things:

- **Selector stubs.** Newer compilers call `_objc_msgSend$NAME`, which no file defines.
- **`__objc_imageinfo`.** Each object has a record of its compiler, and the runtime expects one for
  the image. Flags stay if all files have them, Swift's ABI must be the same everywhere, and the
  oldest version of the language counts. This follows Apple's `ld`. LLD drops that version.
- **`-ObjC`.** It loads archive members with a class or category, or with Swift code. As in
  LLD, those with classes come first, and libraries that objects ask for are not affected.
- **`__DATA_CONST`** also holds the lists of classes, categories and protocols.

The stubs and the record form an object that is added to the link when all others are known
(`Objc.object`). So layout, relocation and `field_exact` need no case for them.
The audit then decodes the stubs in the finished file.

LLD also merges categories into classes, makes method lists relative and shares equal selector
references. Those only make the output smaller, so the options for them are ignored.

## Unwind records

A function's compact encoding can defer to a record in `__eh_frame`. Rust, Swift's `async`
functions and C++ that uses Apple's headers need this. Old objects may have only the record.
Its fields hold distances, some without a relocation and some relative to a symbol
that another file can replace. `ObjectFile.settle` turns each into a relocation against
the file's own function, and then the records are pieces like any other:

- A record stays only if its function does. It brings the shared part that it starts from.
- If a function has a compact encoding that says everything, its record is left out.
- Records follow each other without gaps, since a zero would end the table.

## Swift

Swift needs nothing of its own in the output. Objects ask for their libraries, and `$ld$`
names in the SDK say where a name was in older systems. The same install name can then stand for
several libraries, whose names count together.

If a library passes on a public one, which is one directly in `/usr/lib` or a framework of the system,
its names come from the public library itself. An older version of the first may not pass
them on. `-no_implicit_dylibs` turns this off.

## Choices

- **Chained fixups** are the default from macOS 12, as in Bald. LLD starts with
  13 on arm64. Older systems get the opcode streams, without lazy binding.
- **Pointers with a tag.** The top byte of a pointer can hold anything. Clang sets
  its top bit in C++ type information.
- **Weak definitions.** Only visible ones are shared between images. A strong
  definition that replaces a library's weak one is announced to dyld.
- **Atomic output.** The linker writes a new file and renames it. macOS remembers
  the signature of a file it has run, so changing one in place would break it.

## Limits

These are errors:

- x86-64 (stream 47).
- Aliases, symbols with a resolver and LTO.
- Branches beyond 128 MB, since there are no range extension thunks.
- Unknown options.

These only make the output larger or harder to debug:

- Equal strings and literals are not merged.
- `-g` does not add the table that leads debuggers from an image to its objects.

## Tests

`macho_link_basic.py` runs the programs of [the corpus](macho-programs.md) and
compares the names in every image with LLD's. It checks options, errors, and that equal
inputs give equal files. `MachoLinkAuditReplay` changes one byte of an image at a time, signs
it again, and runs the audit. The test allows it to miss only changes to bytes that nothing
reads, such as padding after names and the UUID.

`macho_link_random.py` links random C programs, split between a program, an archive and a
dylib, and compares what they print with LLD's. It found that Clang can leave thread-local
descriptors unaligned, so the linker aligns them.

The `lean` job of `macho-programs.yml` links every program, Swift's too, against the
macOS SDK and runs it on Apple silicon.
