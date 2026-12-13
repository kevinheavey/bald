# Static ELF32 validator

Check a little-endian i386 executable against all direct objects supplied
in original order. Include the startup assembly defining `_start`.

```sh
cargo run --release -p bald-validate-elf32 --example validate-elf32 -- \
    ./out start.o work.o values.o
```

Exit 0 means verified under this profile. Exit 1 indicates contradictory
output. Exit 2 indicates unsupported inputs, layout, or invocation.

## Scope

* Ordinary text, read-only data, writable data and BSS. Unstripped static
  output with strong global definitions and a non-executable stack.
  Input and output must use ELF32 headers and 32-bit extents.
* Check aligned placement, load permissions, ordinary bytes, padding, symbol
  values, symbol sizes and the entry point. File symbol and comment contents
  are outside the claim.
* Each R_386_32, R_386_PC32 or direct static R_386_PLT32 field takes its
  implicit addend from the four input bytes. Check the word modulo 2^32.
  Segment and section extents cannot wrap around the address space.
* No GC, archives, scripts, requested bases, dynamic loading, GOT, TLS,
  weak resolution, debug information or unwind tables are covered.

## Cross-toolchain controls

The ignored test needs Clang and GCC with i386 support, `ld.lld`, a Bald
ELF driver and `qemu-i386`. It links both compilers' freestanding objects
with both tools, executes every original image and checks altered addends,
fields, headers, symbols and padding. It needs no 32-bit system libraries.

```sh
BALD_INTERNAL_TEST_GC_LINKER="$ld" cargo test --release -p bald-validate-elf32 -- --include-ignored
```
