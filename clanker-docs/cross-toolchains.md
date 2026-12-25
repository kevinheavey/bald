# Cross toolchains

Bald as the only linker of real cross-compiling toolchains, compared with each
one's usual linker. Runs of 2026-12-24 on x86-64 Linux; target programs ran
under QEMU's user mode, on the target's own loader. "LLD mode" is Bald named
`ld` or `ld.lld`, "GNU mode" is Bald named `ld.bfd`.

## Faults found, all fixed

| Where | Fault |
| --- | --- |
| NDK, `-fsanitize=memtag` | LLD mode refused `--android-memtag-mode=` and its kin, which LLD 23 dropped and Clang up to 22 passes |
| NDK, x86, API 29 and later | An imported thread-local got `R_386_TLS_TPOFF32`, which Android's loader refuses |
| uClibc-ng, all targets | In LLD mode a program with thread-locals crashed in the loader: `PT_TLS` came before `PT_DYNAMIC` |
| uClibc-ng, i386 | LLD mode took the `__get_pc_thunk_bx` of `crti.o` and `crtn.o` for a duplicate |
| uClibc-ng, SH-4 | Its libc's `R_SH_REL32` words were refused, its loader did not find `_DYNAMIC` in the GOT (nor would m68k's), and `--verbose` named another format than GNU ld |
| glibc, riscv32 | GNU mode refused an address in a `.dword` of a PIE, so glibc's configure turned static PIE off |
| musl, SH-4 | Objects for the J2 were refused, and LLD mode wrote text relocations that musl's loader does not apply |

## Android NDK r30 (Clang 21, LLD 21)

The reference is the NDK's `ld.lld`. The loaders came from Google's system
images: arm64 API 31 and 36, armv7 API 25, x86 and x86-64 API 30.

| What | How much |
| --- | --- |
| A C++ program, a library and a plugin (exceptions, thread-locals, threads, version script) | About 40 option sets on each of arm64, armv7, x86, x86-64 and riscv64 |
| Packed relocations, decoded | 5 option sets on 5 ABIs |
| `llvm-strip` and `llvm-objcopy` afterwards | 5 operations on 8 or 9 option sets for each ABI |
| Static programs | 6 option sets on 7 targets |
| Rust program and `cdylib` | 6 option sets on 6 targets |
| `ndk-build` and CMake | 5 ABIs each |
| Relinks after edits | 6 edits in 11 configurations |
| OpenSSL 3.5.0 | arm64; armv7's crashes in QEMU with either linker |

Not run, only compared in structure: dynamic riscv64 programs (no system image
was found), and RELR and native dynamic thread-locals on armv7. HWASan, and ASan
on arm64, crash in QEMU with either linker. cargo-ndk itself was not used.

## musl, uClibc-ng and glibc toolchains

- C and C++ programs with exceptions, threads, thread-locals and `dlopen`, as
  dynamic, static and static PIE programs: 24 comparisons for each of 16
  toolchains from musl.cc (GCC 11.2.1) and Bootlin (GCC 15.3.0).
- musl's libc-test on AArch64 and riscv64 has the same outcomes with Bald as
  with GNU ld, apart from three riscv64 tests that failed once and passed five
  times when run alone. GNU ld crashes on `-static-pie -static`, and Bald
  refuses it.
- Sysroots, library scripts, search paths, multilib and indirect `DT_NEEDED`:
  370 comparisons with GNU ld 2.42. GNU mode agrees in all.
- Rust 1.100.0 for 7 musl targets, with static PIE.
- Zig 0.17.1 cannot use another linker, and so neither can cargo-zigbuild. The
  link lines that `zig cc` printed for x86, x86-64, ARM, Thumb, AArch64 and
  riscv64 link with Bald.

## Binutils and GCC

Binutils 2.45 for AArch64, linked with GNU ld and with both modes of Bald: all
5,744 configure answers and the outcomes of `check-binutils` and `check-gas`
are the same.

GCC 15.2.0 (C and C++, AArch64 musl) was built with Bald named `ld` as host and
target linker. A slice of its test suite ran with each target linker:

| Linker | C passed, failed | C++ passed, failed |
| --- | --- | --- |
| GNU ld 2.45.1 | 9,018, 1 | 3,054, 3 |
| Bald, GNU mode | the same tests | the same tests |
| Bald, LLD mode | 9,003, 9 | 3,053, 4 |

What LLD mode fails follows from its rules: eight objects need an executable
stack without `-z execstack`, and one link has `-r` with `--export-dynamic`.

**Name Bald `ld.bfd`, not `ld`, when building a toolchain.** In LLD mode, as
with LLD, GCC's configure turns off the LTO plugin and the symbol versions
of libstdc++, which changes that library's ABI. In GNU mode the only different
answer is the `DT_RUNPATH` default, where Bald agrees with distributions' GNU ld.

## Buildroot systems

Buildroot 2026.11 with Bootlin's 2026.08-1 toolchains (GCC 15.3.0, binutils
2.45.1) and Linux 6.18.7. Bald in GNU mode stood in for the target's `ld`. For
each link GNU ld ran too, and the exit status, dynamic section, symbols,
relocations and segments were compared.

| System | Linked by Bald | Ran | Links |
| --- | --- | --- | --- |
| AArch64, musl | Kernel (KASLR, RELR), vDSO, modules, programs | Booted | 1,643 |
| riscv64, musl, static | Kernel, vDSO, purgatory, modules, programs | Booted | 764 |
| PowerPC 440, musl | Kernel, vDSO, modules, programs | Booted | 837 |
| ppc64le, glibc | Programs | User mode | 798 |
| x86-64, glibc | Programs | In a chroot | 417 |
| riscv32, glibc | Programs | User mode | 415 |

The booted systems load the dummy, bridge and ext4 modules and run BusyBox,
bash, Lua, strace, e2fsprogs and C and C++ programs with threads, thread-locals
and exceptions. AArch64 also runs OpenSSL, Dropbear and Python with its
extension modules.

Libraries built from source and linked by Bald, then used under user mode:

- musl 1.2.6 for AArch64, riscv64 and PowerPC, also with static PIE.
- uClibc-ng 1.0.59 for ARMv7, i686 and SH-4. C++ was only tried statically. On
  SH-4 that program aborts in QEMU about as often with GNU ld (15 and 5 of 40
  runs, the latter on one CPU) as with Bald (20 and 4).
- glibc 2.42 for riscv32, with C and C++ programs that are dynamic, static,
  static PIE or use `dlopen`. glibc's own test suite was not run.

The remaining differences from GNU ld do not matter to the loader: undefined
aliases of `environ` that nothing refers to, `main` exported on RISC-V, and the
choice of relocation for symbols that cannot be replaced.

Not run: MIPS, which Bald does not support; kernels for ppc64le, x86-64,
riscv32, ARM, i686 and SH-4; and any kernel with a decompressor of its own. The
AArch64 kernel has no GNU ld counterpart, because that GNU ld lacks
`--pack-dyn-relocs=relr`.
