# Verifying multi-object static links on x86-64

A call or pointer in the executable must reach the definition selected
from the current object files, at its address in the current layout. The kernel must map those bytes with the right permissions
and supply zeros for BSS. A cached relink must satisfy the same checks after a
function moves or a different file acquires the strong definition.

## Check an executable against its inputs

On x86-64 Linux, run the following with Python 3, GNU binutils, GCC, the
repository Rust toolchain and an executable temporary directory.

```sh
python3 scripts/verify-static-link-core.py --with-proofs
python3 scripts/verify-static-link-core.py --linker target/debug/bald-elf
python3 scripts/verify-static-link-core.py --check-image ./program start.o first.o second.o
```

The first command runs the Kani proof and native layout test, builds the
linker, and checks the complete links. It needs Kani 0.68.0 installed with
`cargo kani setup`. The second runs the complete links against an existing binary.
The third reads an existing ELF executable and the direct objects in their
original link order. Add `--reserved` for a layout with
`--incremental` text slots. Checking an existing image only reads the files.

The checker supports static little-endian ELF64 x86-64 executables with an
ordinary `_start`, an unstripped symbol table and all four output sections
`.text`, `.rodata`, `.data` and `.bss`. It consumes default-visible strong and weak globals, local
section symbols and ordinary RELA records. Its six encodings are
`R_X86_64_64`, `PC32`, `PLT32`, `PC64`, `32` and `32S`. The input model
covers direct objects with ordinary sections and supported metadata. Archives,
COMDAT selection, garbage collection, identical-code folding, dynamic linking,
TLS, custom scripts and other machines require different semantics.

The Python implementation derives the winning file and symbol index, each
contribution's aligned offset and extent, and each relocation field from the
input records. It compares all initialized contribution bytes, named global
definition values and types, retained named local symbols (including repeated
names in different objects), the entry address, mapped ranges, permissions,
and the file-to-memory boundary for BSS. Alignment gaps and reserved slot
tails may contain linker-selected padding. With a free layout it takes the
four output section bases as inputs to these checks. The fixed-address cases
also check the requested text and data bases.

## Symbolic guarantees

Lean proves the first two of these boundaries for all inputs, and one Kani harness checks the third.

* **From ELF records to a relocated caller.**
  [link_agrees](link-reference.md#from-translated-rust-to-loaded-bytes) runs the translated symbol and
  RELA readers, definition selector and x86-64 replacement writer on the definitions of a name in load
  order. The writer returns the bytes that the loader reads from the linked image.
  [SpanFront](../verification/aeneas/SpanFront.lean) covers the cursor that places the contributions.
* **Field writes and range decisions.** [writer](../verification/aeneas/LinkRepairRefines.lean) gives
  the success decision and every byte of the destination, for any address, addend, offset and buffer.
  A refusal preserves the entire destination.
* **From program headers back to file offsets.** For a two-LOAD image the
  patch segment encoder, ELF segment record reader and address lookup run
  together. Kani checks every serialized program-header field, then queries
  an arbitrary 64-bit address. File-backed bytes map to the exact original
  offset. The memory-only BSS tail and gaps have no file offset. The proof
  supplies the header table's shape and covers the two bytes on either
  side of the initialized-data boundary.

The whole-link suite below checks how the CLI, input parser, name indexing,
cold layout, cache routing and output writer connect these stages. The
per-image checker accepts any number of ordered objects in its supported
subset.

## Whole-link coverage

| Cases | Observation |
| ---: | --- |
| 432 | All six orders of three objects, with absent, weak and strong providers, changed function sizes, alignments and symbol offsets, and both text layout modes. 336 images pass and 96 links reject duplicate definitions or a required undefined name. |
| 24 | Six encodings with endpoint addends or exact representability boundaries. 16 images pass and eight narrow relocations reject a value just outside the interval. |
| 42 | Six persistent-cache histories. The runs observed six initial links, 18 full-link fallbacks, 12 patches and six null links. Every successful output goes through the same image checker. |
| 4 | A freestanding C program compiled as 32 translation units plus its entry object, in both input orders and layout modes. Direct calls, indirect calls, local BSS, cross-file constants and function pointers contribute to the Linux exit status. |

Linux executes every accepted image in this suite. Five further checks change
one property of a valid compiled image at a time. They require the validator
to reject a damaged call displacement, absolute pointer, writable segment's
permissions, BSS memory size and one of the 32 same-named local symbols.

The Rust layout test calls the production segment grouping, address assignment
and ELF header writer together. It reads the serialized headers back by wire
offset and checks every section against its LOAD. Each of the four sections
independently takes one of five lengths (1, 4095, 4096, 4097, 65536) and one
of two alignments (1, 128), giving 10,000 layouts.

```sh
cargo test --locked -p bald-layout-assign-addresses --test static_loads
```
