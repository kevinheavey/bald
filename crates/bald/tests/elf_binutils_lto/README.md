# GNU binutils GCC linker plugin tests

Run on x86-64 Linux with GCC, G++, `liblto_plugin.so`, GNU binutils, and
the static C and math development libraries.

```sh
cargo test --locked -p bald --test elf_binutils_lto
```

The Rust tests port the [binutils 2.44 LTO driver](https://github.com/RTEMS/sourceware-mirror-binutils-gdb/blob/815d9a14cbbb3b81843f7566222c87fb22e7255d/ld/testsuite/ld-plugin/lto.exp).
Each declaration records its upstream line. The [case inventory](../../../../clanker-docs/upstream-test-inventory/cases.csv)
maps 261 entries to the Rust tests. Two PR 28138 reporting branches share
a runtime test.

GCC compiles the upstream C, C++, and assembly fixtures in separate temporary
directories. The driver links through Bald's GNU ELF entry point. The tests
also call Bald directly for relocatable links and use `ar`, `ranlib`, `nm`,
`objdump`, and `readelf` for the checks that run those tools upstream.

PR 12760 checks that Bald emits the warning. The upstream source-location
assertion has its own ignored test because Bald currently omits that location.

```sh
cargo test --locked -p bald --test elf_binutils_lto pr_12760_warning_location -- --ignored
```
