# AArch64 static link validator

Use the ordered direct objects and an unstripped Linux AArch64 executable.
This example runs separately from the linker and accepts no cache or map.

```sh
cargo run --release -p bald-validate-aarch64 --example validate-aarch64 -- \
    ./out start.o work.o values.o
```

Exit 0 means verified under this profile. Exit 1 indicates contradictory
output. Exit 2 indicates unsupported inputs, layout, or invocation.

## Profile

* Little-endian ELF64, System V ABI, static ET_EXEC, 64 KiB load alignment,
  direct strong definitions, default visibility, function entry `_start`,
  non-executable stack markers and no GC. The ordered inputs determine
  ordinary text, read-only data, writable data and BSS placement.
* Compare the complete allocated symbol multiset and all ordinary bytes.
  Decode B and BL signed immediates, ABS64 pointers and adjacent ADRP
  pairs with ADD or unsigned-offset 32/64-bit loads or stores. The
  pair must name the same global symbol and addend with a matching base
  register. Check page and scaled offset separately.
* Check the BTI, PAC and GCS feature intersection and both property
  program headers. This establishes propagation of the input declarations.
  It cannot establish that the compiler instrumented every path correctly.

The caller supplies the complete inputs. No archive selection, linker
script, relaxation, range-extension veneers, TLS, unwind tables, custom
addresses or dynamic loading are covered. File names, comments and
non-allocated metadata payloads are outside the claim.

## Cross-toolchain controls

The ignored test needs Clang with AArch64 support, `ld.lld`, a Bald ELF
driver and `qemu-aarch64`. It compiles two freestanding C objects and one
assembly startup, links each variant with both tools and executes every
original image. The test runs plain, mixed and BTI-declaring inputs. It
also checks a jump to another live function, damaged page pairs, a changed
pointer, incorrect feature notes and other mutations.

```sh
BALD_INTERNAL_TEST_GC_LINKER="$ld" cargo test --release -p bald-validate-aarch64 -- --include-ignored
```
