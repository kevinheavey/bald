# The Lean linker for Mach-O

`MachoLinkMain` links arm64 and x86-64 programs, dylibs and bundles from the command that `clang`
passes to `ld` or `ld64.lld`. It joins the [readers](macho-link.md),
the [relocations](macho-link-relocations.md), the [table writers](macho-tables.md) and the
checkers of [images](macho-image-check.md) and [runtime tables](macho-runtime.md).

```sh
cd verification
export LEAN_PATH=$(mktemp -d)
python3 ../scripts/compile-lean.py MachoLinkMain --deps --exe MachoLinkMain --opt 2
python3 macho_link_programs.py --only '^c-' --linkers lean \
  --linker "lean=$LEAN_PATH/MachoLinkMain"
```

Run the last command where `clang` is the system's. Lean's own Clang has no headers.

## From a command to a file

| Module | Step |
| --- | --- |
| `MachoLinkOptions` | Read the command line, export lists and the options inside objects |
| `MachoLinkResolver` | Give each symbol with a resolver a stub, a helper and a pointer, as ordinary code and data of its object |
| `MachoLinkObjc` | Make an object with what the linker adds for [Objective-C](#objective-c) |
| `MachoLinkInputs` | Find and read files, choose archive members, and repeat while objects ask for more libraries |
| `MachoLinkFrames` | Give every reference of an unwind record in `__eh_frame` a relocation |
| `MachoLinkResolve` | Choose one definition for each name, and follow aliases |
| `MachoLinkLive` | Divide sections into pieces and find those that something needs |
| `MachoLinkPlan` | Decide which symbols need a stub, a GOT cell or an import. Report undefined ones |
| `MachoLinkLayout` | Give every piece an address |
| `MachoLinkOutput` | Work out what the file has to say: relocated fields, dyld's pointers, symbols, exports and unwind rows |
| `MachoLinkThunks` | Make thunks for arm64 calls that cannot reach their target |
| `MachoLinkWrite`, `MachoLinkWriteCommand` | Encode it |
| `MachoLinkAudit`, `MachoLinkObjcAudit` | Read the finished bytes back and compare them with `MachoLinkOutput` |

## What a successful link means

`Output.link` returns bytes only if they pass the audit. `link_sound` proves
that they then satisfy `Sound`. No proof assumes that the writer is right.
`Sound` includes everything that the two checkers establish for any image, and:

- The file has the kind, entry point, libraries, run paths, sections and flags that the command asks for.
- Each chosen definition is a global definition of that name in its object.
- The image contains exactly the pieces that something needs. Each is in the
  right section, aligned, and apart from the others.
- Bytes between relocated fields are those of the input, apart from the opcodes of x86-64
  loads that became `leaq`. Other storage is zero.
- dyld fills in exactly the pointers that the relocations and cells ask for.
  Other fields hold their numbers, and no two fields share a byte.
- Each thunk is in a section of code and jumps to its symbol or the symbol's stub.
- An alias means the same as its target.
- The symbol table, export trie, function starts and unwind table match the inputs.
- The file has a signature exactly if the command or the machine asks for one.
- Each selector stub passes on its own selector, and the image has one record of its compilers.

The program `MachoLinkMain` also checks each image against [the claim about whole links](macho-link-claim.md), which doesn't mention this linker's
plan or layout, and writes only images that meet it.

`MachoLinkProofs` and `MachoLinkObjcProofs` say what follows for a running program. Memory there is what
`Loader.memory` describes, for any slide and any choices of dyld:

| Theorem | Statement |
| --- | --- |
| `field_exact` | Each relocated field holds the value of its [formula](macho-link-relocations.md), as an operand, a number or a pointer |
| `cell_exact`, `stub_exact` | A GOT cell holds its symbol's address, and a stub jumps to the address in its symbol's cell |
| `call_exact` | An arm64 call names its symbol, the symbol's stub, or a thunk that jumps there |
| `load_exact` | An x86-64 `movq` from a cell that became `leaq` puts the symbol's address in the register |
| `byte_exact`, `pieces_apart` | Other input bytes arrive in memory unchanged, and neither pieces nor thunks overlap |
| `alias_exact` | Any file's use of an alias reaches the address of its target |
| `reexport_exact` | dyld finds the names that a dylib passes on from another library, and the name there |
| `live_exact` | A piece is in the image if and only if a chain of references leads to it from a root |
| `unwind_exact` | From every address in a function the unwinder finds its record: the encoding, personality function, exception table, and any DWARF program |
| `message_exact` | A call of `_objc_msgSend$NAME` loads a reference that holds the address of the string `NAME`, and jumps to `_objc_msgSend` |

`target` is the address of a symbol. For a weak definition that is
exported, it is the one that dyld chooses for all images.

The proofs do not cover the command line. That the options mean what `ld` documents, that the
right files were found and that resolution follows LLD's
[order](lean-link-core.md#in-the-order-of-demand) is only tested.

## Unwinding

A function has a compact record, one in `__eh_frame`, or both. x86-64 objects have both for most
functions. If the compact one says how to unwind, the other is left out, as in LLD. Rust, Swift's `async` functions, and C++ frames
that no compact encoding can describe, need the DWARF kind.

An object states most distances inside `__eh_frame` without relocations. `ObjectFile.explicit` replaces
each with a relocation between two symbols, so layout, liveness, relocation and all their theorems
treat a record as ordinary data. A record is live if its function is. It
has no gap before it, since zeros would end the table. The audit compares the unwind program that
libunwind would find with the one in the object.

The table in `__unwind_info` holds only three personality functions. Functions with DWARF records
do not count, because the unwinder reads theirs from `__eh_frame`.

## Calls over 128 MB

An arm64 `bl` reaches 128 MB. The code is divided into groups of up to 96 MB, and each can have thunks after it:
`adrp`, `add` and `br` through x16, which calls may change. A first layout has none and gives the
length of every call. The size of all possible thunks limits how much longer a call can get, so one more
layout is enough. In that layout a call takes a thunk only if it needs one. Smaller programs never have any.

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

## Swift

Swift needs nothing of its own in the output. Objects ask for their libraries, and `$ld$`
names in the SDK say where a name was in older systems. The same install name can then stand for
several libraries, whose names count together.

If a library passes on a public one, which is one directly in `/usr/lib` or a framework of the system,
its names come from the public library itself. An older version of the first may not pass
them on. `-no_implicit_dylibs` turns this off. Names are searched in it together with the first library that passes it on, as LLD does, or
after the whole command line, as [Apple's linkers and Bald do](macho-link-claim.md#which-library-a-name-comes-from) (`Rules.passedLast`).

## Choices

- **Chained fixups** are the default from macOS 12 on arm64 and 13 on x86-64, as in Bald. LLD starts with
  13 on arm64. Older systems get the opcode streams, without lazy binding.
- **Signatures.** arm64 images are signed and x86-64 ones are not, unless `-adhoc_codesign` or
  `-no_adhoc_codesign` says otherwise.
- **Pointers with a tag.** The top byte of a pointer can hold anything. Clang sets
  its top bit in C++ type information.
- **Weak definitions.** Only visible ones are shared between images. A strong
  definition that replaces a library's weak one is announced to dyld.
- **Passing on symbols.** A dylib exports a library's symbol if `-exported_symbol` or
  `-reexported_symbols_list` names it, or through an alias. Programs and bundles do not, as in Bald.
  LLD does it for programs too. A listed name that no library has is an error unless it is a pattern.
  Patterns in `-reexported_symbols_list` are an extension that Bald has too. Apple's linker
  silently leaves out names that only a pattern there matches (seen on macOS 15, 2026-12-23).
- **Aliases** come from `-alias`, `-alias_list` or an object's `N_INDR` symbol. No other name is ever
  bound, so an alias has the same stub and pointer as its target. It is global even if the target is
  hidden, as in Bald, while an alias in LLD is hidden with its target. A missing target is an error, where Bald only warns.
  An alias in an object that competes with another definition [follows LLD](macho-link-claim.md#which-definition-a-name-has), or Apple's linkers with `Rules.aliasStrong`.
- **Resolvers** (`.symbol_resolver`) are called by dyld when another image binds the name. Within the
  image, the name is a stub that calls the resolver the first time. Its address there is the stub's, so it
  differs from the one other images see. Bald refuses such symbols, and LLD links
  them wrongly: it calls the resolver as if it were the function.
- **Atomic output.** The linker writes a new file and renames it. macOS remembers
  the signature of a file it has run, so changing one in place would break it.

## Limits

These are errors:

- arm64e.
- Unwind records with absolute pointers or 64-bit lengths, which Clang does not write.
- LTO, and weak aliases in objects.
- Branches beyond 128 MB inside or past a function that is itself larger than about 100 MB, or with an addend.
- Unknown options.

These only make the output larger or harder to debug:

- Equal strings and literals are not merged.
- Each object keeps its own CIEs in `__eh_frame`, even if they are equal.
- Thunks have no names in the symbol table.
- `-g` does not add the table that leads debuggers from an image to its objects.

## Tests

`macho_link_basic.py` links the programs of [the corpus](macho-programs.md) for both
machines and runs those that Linux can. It compares the names in every image, its export trie, and how each function
unwinds, with LLD's, or with Bald's where LLD cannot link the program. It checks options, errors, and that equal
inputs give equal files. `MachoLinkAuditReplay` changes one byte of an image at a time, signs
it again, and runs the audit. The test allows it to miss only changes to bytes that nothing
reads, such as padding after names and the UUID.

`macho_link_random.py` links random C programs, split between a program, an archive and a
dylib, and compares what they print with LLD's. It found that Clang can leave thread-local
descriptors unaligned, so the linker aligns them. Half of the programs are for x86-64.

`macho_link_thunks.py` links code at the limit of 128 MB and all over a larger range. It decodes every call and
follows it to its symbol, which may take a thunk only if it is out of reach. The `c-far` program of the corpus runs such code.

Larger x86-64 programs can be [compared with LLD's files](macho-apps.md). On 2026-12-23, Lua, its library
and ninja agreed, with and without `-dead_strip`. Here `--bald` names the Lean linker:

```sh
scripts/difftest-macho-apps.py WORK lua-x86_64 liblua-x86_64 ninja-x86_64 --variant plain --variant dead \
  --bald "$LEAN_PATH/MachoLinkMain"
```

The `lean` job of `macho-programs.yml` links every program, Swift's too, against
the macOS SDK. It runs them all on Apple silicon, with Rosetta for x86-64.
