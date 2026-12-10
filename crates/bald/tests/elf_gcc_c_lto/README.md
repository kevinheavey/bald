# GCC C LTO tests

Run on x86-64 GNU/Linux with GCC 14 or newer, its `liblto_plugin.so`, and GNU binutils.

```sh
cargo test --locked -p bald --test elf_gcc_c_lto -- --show-output
```

The Rust harness compiles each upstream C translation unit separately, then
uses GCC to drive Bald's GNU ELF entry point. The test declarations preserve
the upstream optimization matrices, per-file flags, link-only flags, and
linker mode. The harness executes self-checking programs where requested and
checks the upstream symbol, diagnostic, assembly, and compiler dump assertions.
The compile-only families finish after object generation.

The fixtures come from the [GCC testsuite at `153da3d1`](https://github.com/gcc-mirror/gcc/tree/153da3d1078db47d96156e85a92d94e8a7e8a265/gcc/testsuite/gcc.dg/lto).
They use the upstream source layout and are distributed with [GCC's license](fixtures/COPYING3).
The [case inventory](../../../../clanker-docs/upstream-test-inventory/cases.csv)
maps their upstream names to the Rust tests. Tests that need newer compiler
behavior set a per-case GCC minimum. Put the matching `gcc` and `gcc-ar`
on `PATH` to use another GCC installation.

The PowerPC tests require a native GNU/Linux PowerPC64 toolchain with Power10
assembler support. PR 113233 requires a native GNU/Linux LoongArch64 toolchain
with LSX assembler support.

PR 122515 normally builds nine archive members with smaller arrays so it can
run in the regular suite. The original array sizes require more than 5 GiB
of free temporary disk space.

```sh
cargo test --locked -p bald --test elf_gcc_c_lto case_pr122515_upstream_size -- --ignored
```
