# RV64 static link validator

Use the ordered direct objects and the resulting unstripped executable.
The validator reads those bytes only. For a link using `--no-relax`,
supply that flag before the image path. For incremental layouts, add
`--reserved` first. The default profile rejects text reservations.

```sh
cargo run --release -p bald-validate-riscv64 --example validate-riscv64 -- \
    ./out start.o work.o values.o
```

Exit 0 means verified under this profile. Exit 1 indicates contradictory
output. Exit 2 indicates unsupported inputs, layout, or invocation.

## Profile

* Little-endian RV64IM or RV64IMC LP64 static Linux executables with ordinary
  text, read-only data, writable data and BSS, strong global definitions,
  a function named `_start` and a non-executable stack.
* Validate the RISC-V attributes and their program header, including the
  optional 16-byte stack declaration and the Zmmul subset implied by M.
* Compare ordinary bytes in order, admitting a shorter call only for a
  marked AUIPC/JALR pair. Decode either that pair or a JAL with the
  correct link register, or C.J for a tail call. Check direct JAL targets
  and 64-bit pointers. Decode B, CB and CJ displacements and check
  condition and register bits. Compare local targets with translated
  labels, including branches that cross a shortened call in either direction.
  Require the exact alignment NOP count even with `--no-relax`.
* Resolve PC-relative low relocations through their input label at an
  earlier AUIPC. Check the original base register, signed high and low
  parts, instruction bits and final address for each load, store and ADDI.
  Multiple low fields can share one high.
* Translate both ends of each ordinary symbol using the validated size
  changes. Check the published local and global symbols, allowing a linker
  to discard temporary labels.
* Incremental direct links must keep four trailing empty program headers.
  Check the text slot capacity from the post-relaxation contribution size.
  All unused slot bytes must be zero. No moved sections are supported.

The caller supplies complete inputs. No mixed ISA inputs, archives,
GC, scripts, GP-relative relaxation, dynamic loading, TLS or unwind tables
are covered. Non-allocated file names and comment contents are outside the
claim.

## Cross-toolchain controls

The ignored test needs Clang with RV64 support, `ld.lld`, a Bald ELF
driver and `qemu-riscv64`. It compiles two freestanding C objects and an
assembly startup, links each variant with both tools, executes every
original image and checks targeted corruptions. Controls include a valid
jump to a different live function, a wrong low relocation anchor, stale
function size, altered alignment and mismatched architecture attributes.

A second test links in a private executable tmpfs directory. It changes a
data initializer, repeats a link, changes the direct callee, then patches
the data again. Both normal and compressed cases check all original images,
the reported paths, program status and rejection of stale images. Set
`TMPDIR` to an executable tmpfs to run these tests.

```sh
BALD_INTERNAL_TEST_GC_LINKER="$ld" cargo test --release -p bald-validate-riscv64 -- --include-ignored
```
