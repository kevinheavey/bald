# AArch64 static link validator

Use the ordered direct objects and an unstripped Linux AArch64 executable.
This example runs separately from the linker and accepts no cache or map.

```sh
cargo run --release -p bald-validate-aarch64 --example validate-aarch64 -- \
    ./out start.o work.o values.o
```

For explicit section addresses, supply the matching
`--section-start=NAME=0xADDRESS` arguments before the image path. The
library's `validate_at` entry accepts these as name and address pairs.

Exit 0 means verified under this profile. Exit 1 indicates contradictory
output. Exit 2 indicates unsupported inputs, layout, or invocation.

## Profile

* Little-endian ELF64, System V ABI, static ET_EXEC, 64 KiB load alignment,
  direct strong definitions, default visibility, function entry `_start`,
  non-executable stack markers and no GC. The ordered inputs determine
  ordinary text, static `.fini` code, read-only data, writable data and BSS placement.
* Compare the complete allocated symbol multiset and all ordinary bytes.
  Decode B and BL signed immediates, ABS64 pointers and adjacent ADRP
  pairs with ADD or unsigned-offset 32/64-bit loads or stores. The
  pair must name the same global symbol and addend with a matching base
  register. Check page and scaled offset separately.
* A zero-addend ADRP and ADD using the same register throughout may
  become a NOP and ADR. Check the signed byte displacement from the ADR
  instruction itself. Pass `--no-relax` or call `validate_unrelaxed` for
  a link that forbids this rewrite.
* Static PIC code can form addresses through the GOT. Check each
  unrelaxed ADRP and LDR against the same eight-byte slot even when
  instructions for two registers interleave. An adjacent same-register
  pair can relax to ADRP and ADD or NOP and ADR. Every slot must point to
  the selected definition, including slots LLD keeps after relaxation.
  The protected GOT ends at the 64 KiB boundary or uses LLD's explicit
  NOBITS tail to a 4 KiB boundary in its own load.
* If a B or BL target is outside the signed 26-bit instruction range,
  check the complete path through an appended absolute veneer. The code
  must load X16 from the following literal and branch through X16. Every
  veneer must have a caller, the expected literal and matching symbols.
  Protected branches through veneers and interior islands remain unsupported.
* Check the BTI, PAC and GCS feature intersection and both property
  program headers. This establishes propagation of the input declarations.
  It cannot establish that the compiler instrumented every path correctly.

The caller supplies the complete inputs. No archive selection, linker
script, TLS, unwind tables or dynamic loading are covered. File names,
comments and non-allocated metadata payloads are outside the claim.

## Cross-toolchain controls

The ignored tests need Clang with AArch64 support, `ld.lld`, a Bald ELF
driver and `qemu-aarch64`. One compiles two freestanding C objects and one
assembly startup, links each variant with both tools and executes every
original image. The test runs plain, mixed and BTI-declaring inputs. It
also checks a jump to another live function, damaged page pairs, a changed
pointer, incorrect feature notes and other mutations. Another test puts
code in `.text` and `.fini` over 128 MiB apart, in both address orders.
Three calls share two veneers. A valid call to the other veneer and a valid
veneer to the other function must each fail. The relaxation test links
with and without `--no-relax`, then changes the ADR target and registers.
The static PIC cases cover near and far data, swapped GOT slots and a
changed entry left behind by relaxation.

```sh
TMPDIR=/dev/shm BALD_INTERNAL_TEST_GC_LINKER="$ld" cargo test --release -p bald-validate-aarch64 -- --include-ignored
```

## Fixed-slot incremental links

Pass `--reserved` before the image for an incremental link without
explicit section addresses. The validator derives the code reservation
for each contribution and checks unused space, including the final slot
and all four spare program headers. Moving code or retaining prior bytes
in these slots lies outside this profile.

On a host with executable tmpfs, use `TMPDIR=/dev/shm` for the cross tests.
The [edit test](tests/edit.rs) compiles and changes a C leaf and adds or
retargets a dependency. It checks all seven images, including two patches,
a no-op, three full fallbacks and the initial cold link. Each changed step
must reject the stale executable. Only the test reads route diagnostics.
