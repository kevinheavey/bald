# Lean reference linker roadmap

Make the [executable Lean linker](link-reference.md) a drop-in replacement
for GNU ld and LLD on ELF, then prove that Bald produces the same observable
results. Pointing `gcc`, `g++` or `rustc` at it with their ordinary link
command should give a working program.

Then do the same for [PE/COFF, WebAssembly and Mach-O](#the-other-formats),
with a separate linker for each format on a shared core.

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
normally. Never force-push. Streams 12 and up [use branches](#rules-for-these-streams).

## Streams at a glance

Numbers give the priority. The unfinished streams from 1 to 6 can run at the same time.

| Stream | Goal | Best started |
| --- | --- | --- |
| **Finish the linker** | | |
| [1](#stream-1-one-linker) | One command and one pipeline that compiler drivers can call | Now |
| [2](#stream-2-static-elf) | Static glibc programs | Finished |
| [3](#stream-3-x86-64-pic) | Every x86-64 relocation, static PIE with libc | Now |
| [4](#stream-4-dynamic-linking) | Dynamic programs against real shared libraries | Finished |
| [5](#stream-5-tls-and-language-runtimes) | Ordinary C++ and Rust programs | Now |
| [6](#stream-6-output-options) | Debug info, symbol tables, `-r` and common options | Now |
| [7](#stream-7-linker-scripts) | Scripts in every output mode | Static work now, the rest after 1's shared layout |
| [8](#stream-8-other-64-bit-architectures) | TLS, PIE and dynamic output beyond x86-64 | TLS now, dynamic after 1 |
| [9](#stream-9-32-bit-and-big-endian-targets) | Bald's remaining ELF targets | After 1 and 8 |
| **Prove equivalence** | | |
| [10](#stream-10-rust-equivalence) | Fresh Bald links match the reference | After 1 to 3 settle |
| [11](#stream-11-incremental-equivalence) | Incremental Bald links match the reference | After 10 |
| **Other formats** | | |
| [12](#stream-12-shared-core) | Code that every format imports | Now |
| [13](#stream-13-integration) | Merge the format streams and keep CI passing | Now |
| [14 to 19](#pecoff-streams-14-to-19) | Parts of the PE/COFF linker | Now, all at once |
| [20 to 25](#webassembly-streams-20-to-25) | Parts of the WebAssembly linker | Now, all at once |
| [26 to 31](#mach-o-streams-26-to-31) | Parts of the Mach-O linker | Now, all at once |
| [32 to 34](#streams-32-to-34-basic-linkers) | A basic linker for each format | After 12 and the format's own parts |
| [35 to 47](#streams-35-to-47-features) | Features of each format | After the format's basic linker |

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
[`SystemLinkMain`](system-link.md) is a third command. It has no profiles
and takes the options of compiler drivers, but only writes dynamic x86-64
output and static PIE. Its stages and audit are a starting point for the shared pipeline.

**Next**
- Define one job type covering the output kind, machine, inputs and options.
  Write down the stages: read, select, collect, place, relocate, write.
- Share the option parser and input reader, then provide one command. Keep
  the old names as wrappers until the tests move over.
- Share symbol resolution, GC and section placement between static, PIC
  and dynamic output.
- Turn the dynamic profiles into features of one job, one at a time. Retire
  each profile once the general path passes its tests.
- Retire the synthesized glibc startup stub and the fixed import list in
  `LinkReferenceDynamicLibcInput.lean`. System links need neither, but the
  C++, Rust and TLS proofs and tests of the old command still use them.
- Give system links the features that only the old dynamic command has
  before moving its tests over.
- Accept `-static` in system links, or route it to the
  [static library planner](link-reference.md#static-c-library-programs) that
  `LinkReferenceMain` uses. Both now read `libc.a` and handle IFUNC.
  That planner needs `--eh-frame-hdr` for `clang -static`.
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

**Finished.** [The static linker](link-reference.md#static-c-library-programs)
takes the files, libraries and search paths that `gcc -static` or
`g++ -static` passes. CI runs programs using `printf`, `malloc`, `qsort`,
`libm`, threads and C++ exceptions linked that way. Accepting the whole
driver command, and `--eh-frame-hdr` for `clang -static`, is in stream 1.

## Stream 3: x86-64 PIC

Own [x86-64 GOT addressing](link-pic.md), relaxation and TLS code sequences.

**Now:** shared GOT slots, relaxation, RELR and freestanding static PIE.
Every TLS access model relaxes to local-exec. [System links](system-link.md#static-pie)
take the `gcc -static-pie` command, and CI runs C and C++ programs linked that way.

**Next**
- Audit independently linked static PIEs with TLS or unwind tables. Only
  `--check` works for them today.

**Done when** a `gcc -static-pie` program runs, and every x86-64 relocation
Bald accepts is either supported or [listed with a reason](link-pic.md#relocation-codes).

## Stream 4: Dynamic linking

Link dynamic programs against the shared libraries installed on the system.
Own [dynamic metadata](link-dynamic.md), runtime binding and library reading.

**Finished.** [System links](system-link.md) take the exact link command
from `gcc` or `clang` and use the installed libraries and startup files.
CI runs a multi-file C program using stdio, `qsort`, `libm` and pthreads as
PIE and non-PIE. Work that remains on the old dynamic command is in stream 1.

## Stream 5: TLS and language runtimes

Link ordinary C++ and Rust programs, including [unwinding](link-unwind.md)
and [dynamic TLS](link-tls.md).

**Now:** focused C++ exception, RTTI and TLS cases, Rust panics and threads
with a shared `libstd`, and a Rust `staticlib` called from C.

[System links](system-link.md#language-runtimes) run through the `g++`,
`clang++` and `rustc` commands themselves in CI, with static and shared
language runtimes. They read unwind records by their format, whatever the
compiler. The old dynamic command still has lists of known records, which
go away with its profiles in stream 1.

**Next**
- Read FDEs with 8-byte PC fields in the old static command, for
  `clang -mcmodel=large -static`. It fails with "unsupported allocated section
  type, flags or unwind record". Dynamic and static-pie links accept them.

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

## The other formats

Write a Lean linker for PE/COFF, WebAssembly and Mach-O like the
[ELF system linker](system-link.md). It takes the command that a compiler
driver passes, writes the file, then reads the finished bytes back and
checks them against a specification. A theorem says that every successful
link passed. The limits at the top of this document apply here too. LLD is
the reference: `lld-link` and `ld.lld` for PE, `wasm-ld` and `ld64.lld`.

**Now:** only shared types exist, in `CoreLink.lean`, `PeLink*.lean`,
`WasmLink*.lean` and `MachoLink*.lean` under `verification/`. The input types
were tried on 2026-12-22 with throwaway readers on Clang 18 objects: PE for
x64, ARM64 and i386, Mach-O for arm64 and x86-64, and wasm32 and wasm64.
Counts of sections, symbols and relocations matched LLVM's tools. The
output types (`*View.lean`) and the resolution types in `CoreLink.lean` have
only been compiled. Expect to correct them.

### Rules for these streams

- **Import, don't copy.** A format imports `CoreLink*` modules and its own.
  It never imports another format or an ELF module. When a second format
  needs something, move it into the core. If ELF already has it, ask for
  it from stream 12 instead of writing it again. `scripts/check-lean-formats.py --imports`
  checks the imports. Reviewing for copies is up to you and stream 13.
- **Stay in your files.** Each stream below lists the names it owns, where
  `*` stands for any ending. Tests are `verification/pe_link_*.py`,
  `wasm_link_*.py` and `macho_link_*.py`. Modules ending in `Main` or `Replay` become
  executables. The check finds modules and tests by name, so there is no list to edit.
- **Types have one owner.** The first stream listed with a type changes it.
  Others use a local workaround and describe the change they need in
  their commit message. Adding a field is cheap now, so ask early.
- **Use branches.** Push to the branch your session was given, or to
  `lean/stream-N`. End each commit message with a line `Stream: N`. Every pushed commit
  must pass `scripts/check-lean-formats.py --format F` and be ready to merge.
  Only stream 13 pushes this work to `main`. Merge `main` into your branch often.
- **Report Bald's bugs.** Test the checkers on files from Bald as well
  as LLD, starting before there is a Lean linker. Reduce a wrong Bald output to a
  test and fix Bald in a separate commit.

### Stream 12: Shared core

Own `CoreLink*`. Move general code out of the ELF system linker into the
core, with ELF as its first user.

**Now:** the core has byte readers and a few types. `SystemLinkOptions`
defines its own `Result` and `require`. Archive files are read by both
`LinkAr` and `SystemLinkInput`, and archive members are selected by both
`LinkResolve` and `SystemLinkResolve`.

**Next**, in this order, since other streams wait for the first items
- Make the ELF system linker use the core's `Result`, `require` and names.
- Archive files: regular and thin, with GNU, BSD and COFF member names.
- Symbol resolution over `Summary` and `Join`: the global table and the
  archive search loop. Keep ELF visibility, versions and shared libraries
  in ELF modules.
- Live code: a worklist over any numbering of pieces and references.
- Fixups and layout: patch fields into contents, align, and check that
  ranges are apart, with proofs that other bytes are copied unchanged.
- Response files and command line splitting.

Streams 1 to 6 edit the same ELF files. Read their recent commits first and move one
piece per commit. The ELF tests and proofs must pass after each one.

**Done when** the ELF system linker and one other format use every core
module, and no core module mentions a format.

### Stream 13: Integration

Own the merges, `scripts/check-lean-formats.py` and the `formats` job in
`.github/workflows/kani.yml`. Write no linker features.

- Look for new commits on the streams' branches. Merge each into `main`
  after the full check passes on the result. Return a broken one to its
  stream with the error, and fix only small conflicts.
- Add the packages that tests need, such as LLD, Node and Wine, to the CI job.
- Look for the same code in two formats and send it to stream 12.
- Settle type changes that affect several streams.

**Done when** the other format streams are finished.

### PE/COFF: streams 14 to 19

| Stream | Owns | Work | Done when |
| --- | --- | --- | --- |
| 14 Reader | `PeLinkInput`, `PeLinkRead*` | Objects (ordinary and bigobj), short import records, older import library members, `.drectve` text | It reads all of the mingw-w64 import libraries installed on Linux and Clang objects for three machines, agreeing with `llvm-readobj` |
| 15 Image checker | `PeLinkView`, `PeLinkImage*` | Headers, sections, imports, delayed imports, exports, base relocations | A proved check accepts LLD and Bald images and rejects damaged ones |
| 16 Runtime checker | `PeLinkRuntime*` | Exception directory and unwind records, TLS, load configuration, resources | As 15 |
| 17 Relocations | `PeLinkReloc*` | Formula, range and encoding of each IMAGE_REL type on x64, ARM64 and i386 | Every type Bald accepts is covered or listed with a reason, and agrees with LLD on examples |
| 18 Tables | `PeLinkTables*` | Write import, export, base relocation and exception tables, and import thunks | Decoding each written table is proved to give back its contents |
| 19 Programs | `pe_link_programs*` | Capture `clang` and MinGW `gcc` link commands. Link with LLD and Bald, then run under Wine | A corpus from a C program without a CRT to C++ exceptions and DLLs, with output compared |

### WebAssembly: streams 20 to 25

| Stream | Owns | Work | Done when |
| --- | --- | --- | --- |
| 20 Reader | `WasmLinkModule`, `WasmLinkInput`, `WasmLinkRead*` | The module decoder first, since 21 and 22 need it. Then `linking`, `reloc.*`, `target_features` and `dylink.0` | It reads all of wasi-libc and Rust's wasm32 libraries, agreeing with `llvm-readobj` |
| 21 Validity | `WasmLinkValid*` | WebAssembly validation: types, stacks, index spaces, constant expressions and limits | A proved check agrees with Node on LLD and Bald modules and on damaged ones |
| 22 Meaning | `WasmLinkMeaning*` | State what a link must preserve: each body equals its input except at relocated fields, which refer to the chosen definition | It accepts LLD and Bald links given their inputs, and rejects a call of the right type to the wrong function |
| 23 Relocations | `WasmLinkReloc*` | Formula and encoding of each R_WASM type, including padded LEB fields | As 17 |
| 24 Tables | `WasmLinkTables*` | Encode every module section, merge equal types, and write names and `dylink.0` | As 18 |
| 25 Programs | `wasm_link_programs*` | Capture `clang` and `rustc` commands. Link with LLD and Bald, then run in Node | A corpus from freestanding C to WASI, C++, Rust and threads, with output compared |

### Mach-O: streams 26 to 31

Links can be checked on Linux. Running the programs needs a Mac or a macOS CI
runner, so 31 should prepare tests that run there in one command.

| Stream | Owns | Work | Done when |
| --- | --- | --- | --- |
| 26 Reader | `MachoLinkInput`, `MachoLinkRead*` | Objects, atoms, dylibs, `.tbd` files and universal files | It reads Clang and Rust objects and hand-written `.tbd` files, agreeing with `llvm-readobj` |
| 27 Image checker | `MachoLinkView`, `MachoLinkImage*` | Load commands, segments, chained fixups, older dyld opcodes, export trie, symbol table | As 15 |
| 28 Runtime checker | `MachoLinkRuntime*` | Compact unwind, `__eh_frame`, thread-locals, function starts, code signature | As 15, including every page hash |
| 29 Relocations | `MachoLinkReloc*` | Formula and encoding of each type on arm64 and x86-64, with paired records and GOT relaxation | As 17 |
| 30 Tables | `MachoLinkTables*` | Write chained fixups, the export trie, stubs, unwind info and an ad-hoc signature | As 18 |
| 31 Programs | `macho_link_programs*` | Capture `clang` and `rustc` commands. Link with `ld64.lld` and Bald, and run on a Mac | A corpus from C to C++ exceptions, Objective-C and dylibs, with output compared |

### Streams 32 to 34: basic linkers

One session per format joins the finished parts: 32 is PE for x64, 33 is
wasm32 and 34 is Mach-O for arm64. Each owns `PeLink*`, `WasmLink*` or
`MachoLink*` names that no other stream lists. Start with PE, which will show where
the core still assumes ELF. Do resolution, live code, layout and writing
in that order. State the meaning of a successful link and prove that the linker's
own check implies it.

**Done when** the C programs of the format's corpus link from the exact driver
command, run, and pass in CI.

### Streams 35 to 47: features

Give each its own modules and tests when it starts. Every one is done when
its programs in the corpus link, run and pass in CI.

| PE/COFF | WebAssembly | Mach-O |
| --- | --- | --- |
| 35 DLLs, exports and import libraries | 40 C++ and exceptions | 44 Dylibs and bundles |
| 36 Exceptions and unwinding | 41 Rust | 45 C++ and unwinding |
| 37 Thread-locals, the MinGW and MSVC runtimes, C++ and Rust | 42 Threads and shared memory | 46 Thread-locals, Objective-C and Swift |
| 38 ARM64 | 43 Shared modules and wasm64 | 47 x86-64 |
| 39 i386 | | |

Proving that Bald's Rust matches these linkers comes later, following
streams 10 and 11.

## Not planned

AMDGPU, LTO compilation and PDB files are outside this roadmap. Add streams
here if that changes, instead of starting another document.
