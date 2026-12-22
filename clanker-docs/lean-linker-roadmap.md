# Lean reference linker roadmap

Make the [executable Lean linker](link-reference.md) a drop-in replacement
for GNU ld and LLD on ELF, then prove that Bald produces the same observable
results. Pointing `gcc`, `g++` or `rustc` at it with their ordinary link
command should give a working program.

Drop-in use has these limits:

- **Behavior, not bytes.** Programs must run as they would with GNU ld or
  LLD. The layout may differ.
- **Simple before fast.** It must be fast enough to run on real test programs.
  Prefer simple code, and one general rule over a profile for each kind of input.
- **No option silently ignored if it matters.** Support options that affect
  the program. Accept and ignore those that only affect performance, such as
  thread counts. Reject anything else with a clear error.
- **No LTO compilation.** Reject LTO inputs that need compiling. Link the
  object files the compiler produces from them.

This is the only roadmap for the Lean linker. To start a session, say
"work on stream N of `clanker-docs/lean-linker-roadmap.md`".

## Working on a stream

1. Read your stream, the documents it links and recent commits on `main`.
   Rerun the failing examples, since they may have been fixed. They were
   checked at `162398c65a` (2026-12-22).
2. Take the first unfinished item under **Next**. Reproduce the failure
   with a small input, fix the general cause and add a test which also
   compares GNU ld or LLD and Bald where they support the input.
3. Keep proofs current with the code. A new feature needs a statement of
   what the output means, not just a successful link.
4. Keep changes in focused modules and stay within your stream. If
   another stream's feature is missing, use a small fixture and carry on.
5. When an item lands, delete it here in the same commit and put lasting
   detail in the feature document. A stream is finished when its
   **Done when** programs link, run and are tested in CI.

Push small, tested commits directly to `main` unless your session was told
to use a branch. If `main` moves, rebase, rerun the checks and push
normally. Never force-push.

## Streams at a glance

Numbers give the priority. Streams 1 to 6 can run at the same time.

| Stream | Goal | Best started |
| --- | --- | --- |
| **Finish the linker** | | |
| [1](#stream-1-one-linker) | One command and one pipeline that compiler drivers can call | Now |
| [2](#stream-2-static-elf) | Static glibc programs | Now |
| [3](#stream-3-x86-64-pic) | Every x86-64 relocation, static PIE with libc | Now |
| [4](#stream-4-dynamic-linking) | Dynamic programs against real shared libraries | Now |
| [5](#stream-5-tls-and-language-runtimes) | Ordinary C++ and Rust programs | Now; whole programs need 4 |
| [6](#stream-6-output-options) | Debug info, symbol tables, `-r` and common options | Now |
| [7](#stream-7-linker-scripts) | Scripts in every output mode | Static work now, the rest after 1's shared layout |
| [8](#stream-8-other-64-bit-architectures) | TLS, PIE and dynamic output beyond x86-64 | TLS now, dynamic after 1 |
| [9](#stream-9-32-bit-and-big-endian-targets) | Bald's remaining ELF targets | After 1 and 8 |
| **Prove equivalence** | | |
| [10](#stream-10-rust-equivalence) | Fresh Bald links match the reference | After 1 to 3 settle |
| [11](#stream-11-incremental-equivalence) | Incremental Bald links match the reference | After 10 |

Stream 1 moves code the other streams edit, so it should land in small
steps and leave behavior unchanged in each one. Streams 10 and 11 come
last because their proofs have to follow every change to the reference.
Until then, keep the existing proofs passing.

## Stream 1: One linker

Give the reference one command and one pipeline. Own shared structure and
the options compiler drivers pass. Leave linking features to the other streams.

**Now:** `LinkReferenceMain` and `LinkReferenceDynamicMain` have different
options, input readers and layout code. Each then picks among special
profiles, such as TLS provider, TLS consumer, glibc startup and language
library. Valid inputs can fail because no profile fits the combination.

**Next**
- Define one job type covering the output kind, machine, inputs and options.
  Write down the stages: read, select, collect, place, relocate, write.
- Share the option parser and input reader, then provide one command. Keep
  the old names as wrappers until the tests move over.
- Share symbol resolution, GC and section placement between static, PIC
  and dynamic output.
- Turn the dynamic profiles into features of one job, one at a time. Retire
  each profile once the general path passes its tests.
- Keep the comparison and audit tools out of the linker's own modules.
- Accept every option in the link commands of `gcc`, `g++`, `clang` and
  `rustc`, such as `-m elf_x86_64`, `-plugin` and `--eh-frame-hdr`. Follow
  the option rule at the top of this document. Add a test that captures those commands.
- Write down the end-to-end equivalence theorem for a static x86-64 link,
  without proving it, and check that the pipeline can state it. Stream 10 proves it.

**Done when** one command handles every output kind and accepts the options
drivers pass, no profile dispatch remains, and a new reader can follow a link from input to output.

## Stream 2: Static ELF

Link static x86-64 executables against the system's `libc.a`.

**Now:** freestanding GCC, Clang and Rust objects, with archives, COMDAT,
COMMON, merging, visibility, versions and GC. See [the reference](link-reference.md).

**Next**
- Read the `.note.gnu.property` sections in glibc's startup files and
  `libc.a`. Extracting `getpid`, `memcpy` or `printf` currently fails with
  "malformed GNU property note".
- Accept `crt1.o`, `crti.o`, `crtbeginT.o`, `crtend.o` and `crtn.o`.
  `crt1.o` and `crtbeginT.o` fail with "unsupported allocated section type,
  flags or unwind record". `.init` and `.fini` are only accepted as call fragments.
- Support IFUNC in static output, with IRELATIVE records between
  `__rela_iplt_start` and `__rela_iplt_end`. glibc's `memcpy` needs it.
- Accept nested groups and the remaining mergeable and link-order records.

**Done when** static glibc programs using `printf`, `malloc`, `qsort` and
threads run, from the same inputs `gcc -static` passes. Initial-exec TLS
comes from stream 3.

## Stream 3: x86-64 PIC

Own [x86-64 GOT addressing](link-pic.md), relaxation and TLS code sequences.

**Now:** shared GOT slots, relaxation, RELR and freestanding static PIE.
Static links accept local-exec TLS only.

**Next**
- Accept initial-exec TLS in static and static PIE links, then relax
  general-dynamic, local-dynamic and TLSDESC to local-exec. An `extern
  __thread` read built with either `-ftls-model=initial-exec` or `-fPIC`
  currently fails with "expected TLS relocation".
- Link a static PIE from `rcrt1.o` and `libc.a`, using stream 2's IFUNC support.
- Audit independently linked static PIEs with TLS or unwind tables. Only
  `--check` works for them today.
- List the x86-64 relocation codes Bald accepts and cover the missing ones.

**Done when** a `gcc -static-pie` program runs, and every x86-64 relocation
Bald accepts is either supported or listed here with a reason.

## Stream 4: Dynamic linking

Link dynamic programs against the shared libraries installed on the system.
Own [dynamic metadata](link-dynamic.md), runtime binding and library reading.

**Now:** shared objects and PIEs with PLT, COPY, IFUNC, versions, version
scripts and `dlopen`. A C `main` that calls `printf` runs.

**Next**
- Resolve libc imports from the real `libc.so.6`. `--glibc` uses a fixed
  list of functions in `LinkReferenceDynamicLibcInput.lean`, so `qsort`,
  `fopen`, `fputs` and `stdout` fail with "unresolved import". Supplying
  `libc.so.6` as an input also fails.
- Accept `Scrt1.o`, `crti.o`, `crtbeginS.o`, `crtendS.o` and `crtn.o`, then
  retire the synthesized startup stub.
- Search `-L` directories for `-l` names, including linker scripts such as
  `libc.so` that use `GROUP` and `AS_NEEDED`.
- Link non-PIE dynamic executables. The command requires `-pie` or `-shared`.
- Accept general section names, flags and alignments in place of the
  fixed set of families.

**Done when** the exact link command from `gcc` for a multi-file C program
using stdio, `qsort`, `libm` and pthreads works as PIE and non-PIE.

## Stream 5: TLS and language runtimes

Link ordinary C++ and Rust programs, including [unwinding](link-unwind.md)
and [dynamic TLS](link-tls.md).

**Now:** focused C++ exception, RTTI and TLS cases, Rust panics and threads
with a shared `libstd`, and a Rust `staticlib` called from C.

**Next**
- Link C++ programs using `new`, `delete` and `std::cout`. These fail
  with "unresolved import". Read `libstdc++.so.6` and `libgcc_s.so.1`
  through stream 4's library reader.
- Link a Rust binary with TLS, such as one that uses `HashMap`, against a
  shared `libstd`. It fails with "missing executable TLS definition".
- Read rustc's `.rlib` indexes, which fail with "extra archive index data",
  then link a default `rustc` binary from its rlibs.
- Parse CIEs, LSDAs and RTTI by their formats. Replace lists of
  recognized compiler records where a general reader can do the job.

**Done when** the exact link commands from `g++` and `rustc` work for
programs using iostreams, containers, exceptions, `HashMap`, threads and
panics.

## Stream 6: Output options

Produce the non-loaded output and options that real builds rely on.

**Now:** the output has the sections needed to run. Debug sections are dropped,
shared objects have no `.symtab`, and the options below are rejected.

**Next**
- Keep and relocate debug sections, including compressed input and
  `--compress-debug-sections`.
- Write `.symtab` in dynamic output. Support `-s`, `-S` and `--build-id`.
- Add `--wrap`, `--exclude-libs` and `-Map`.
- Add `-r` and `--emit-relocs`.
- Add `--icf` with a proof that folding preserves observable behavior,
  including address comparisons.
- Compare Bald's [option list](compatibility.md#command-line-compatibility) with the reference. Implement
  options that affect program behavior and list those left out.

**Done when** GDB can debug a reference-linked C++ program, `-r` output
links again to an equivalent program, and every Bald ELF option is
supported or listed as out of scope.

## Stream 7: Linker scripts

Apply one [script engine](link-reference.md#script-placement) to every kind of output.

**Now:** `SECTIONS`, `MEMORY`, `PHDRS`, `OVERLAY`, `PROVIDE`, `KEEP` and
sorting work for static x86-64. Static PIE and other architectures support
a subset. The dynamic command has no `-T`.

**Next**
- Allow `PHDRS` in PIC links, which currently fails with "explicit PHDRS
  are unsupported for PIC links".
- Allow `OVERLAY` outside the static x86-64 profile, or record why a target
  should reject it.
- Accept `-T` for shared objects and dynamic PIEs.
- Link with the default scripts printed by `ld.bfd --verbose`, and with a
  Linux kernel or embedded firmware script. Fix what they expose.

**Done when** GNU ld's default scripts for static, PIE and shared output
work, plus one real kernel or firmware script.

## Stream 8: Other 64-bit architectures

Bring [AArch64, RV64, LoongArch64 and PowerPC64 ELFv2](link-arch.md) up to
x86-64. Finish AArch64 first, then RV64.

**Now:** static executables with relaxation, range extension and frames.

**Next**
- Add local-exec, then initial-exec TLS. `__thread` fails on all four with
  "unsupported external symbol or visibility".
- Add static PIE. It fails with "-static-pie requires x86-64".
- Add shared objects and dynamic executables on the shared pipeline. The
  dynamic command fails with "expected x86 ELF". Factor the PLT, GOT
  and dynamic relocation encodings into the architecture backend.
- Build unwind indexes and link the cross-compiled C, C++ and Rust programs
  used by streams 4 and 5.

**Done when** those programs run under QEMU on all four architectures.

## Stream 9: 32-bit and big-endian targets

Cover the other ELF targets Bald supports: i386, x32, ARM, PowerPC,
s390x, m68k, SPARC V9 and SH-4.

**Now:** the linker reads only little-endian ELF64 with RELA relocations.

**Next**
- Make the ELF reader and writer generic over word size and byte order.
- Support REL relocations with addends stored in place.
- Add i386 first, then ARM with Thumb interworking, then s390x as the first
  big-endian target. Follow with the remaining targets.

**Done when** each target links and runs a static and a dynamic C program
under QEMU.

## Stream 10: Rust equivalence

Prove that a fresh Bald link has the same observable result as the
reference, using [translated Rust](link-reference.md#from-translated-rust-to-loaded-bytes).

**Now:** for static, non-PIE x86-64, the translated writers produce the
reference's bytes for every initialized section. The proof covers binding,
symbol values and sizes under stated assumptions. Lean still supplies
the traversal, some input decoding and the glue between crates.

**Next**
- Start from the theorem stated in stream 1, which runs from input files to
  the output file. List each remaining assumption in one place.
- Extend it from section contents to the ELF header, program headers and
  entry point, reusing the [header proofs](dyn-headers.md).
- Replace the Lean archive search, declaration scan and object traversal with
  translated Rust. Remove the projections between separately translated types.
- Cover merged sections, then GOT references, TLS and script placement.
- Reduce the assumptions on hash tables, name hashes and parallel work.
  Record those that remain as trusted.
- Extend the theorem to static PIE, then dynamic output.

**Done when** one theorem covers a complete static x86-64 link and its
assumptions concern only the compiler, OS, libraries and translation tool.

## Stream 11: Incremental equivalence

Prove that an incremental Bald link has the same observable result as a
fresh reference link.

**Now:** the Lean repair is [proved equal to a fresh Lean link](link-history.md#incremental-elf-writes-in-lean)
for any edit history. Bald's own repairs are checked on recorded histories.

**Next**
- Prove that every Rust path supplies a [sufficient set of objects](link-certificate.md#limits-and-reproduction)
  to repair, or falls back to a full link.
- Derive the allocator's free intervals and ownership from the Rust planner.
- Translate more of the replacement path, joining stream 10's theorem at
  symbol resolution and section writes.
- Add histories for each feature as it reaches the reference, and
  generate random edits as well as fixed sequences.

**Done when** a theorem says that each successful static x86-64 incremental
link agrees with a fresh link, and any other outcome preserves the old
file or runs a full link.

## Not planned

Mach-O, PE/COFF, WebAssembly, AMDGPU and LTO compilation are outside this roadmap. Add
streams here if that changes, instead of starting another document.
