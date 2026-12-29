# Windows programs for testing linkers

[This test](../verification/pe_link_programs.py) builds
[small C, C++ and Rust programs](../verification/pe_link_programs/) for Windows.
It links them with LLD, GNU ld and Bald, and compares their output and exit
status under Wine. It is stream 19 of the [Lean linker roadmap](lean-linker-roadmap.md),
and gives the [PE/COFF streams](lean-linker-roadmap.md#pecoff-streams-14-to-19)
commands to accept and images to check.

```sh
python3 verification/pe_link_programs.py                      # builds bald-pe
python3 verification/pe_link_programs.py --only dll --keep /tmp/corpus
python3 verification/pe_link_programs.py --lean PATH --only bare
```

`--vary COUNT --seed N` links COUNT times with random options that must not change
what a program does, and leaves out GNU ld. If `LEAN_PATH` holds the [runtime checker](pe-runtime.md),
it must accept each file. With `PeLinkMeaningReplay` there, every link has to be
[right](pe-link-claim.md) for its inputs too, with or without `--vary`. The exception is a random
`--export-all-symbols`: the checker does not know all the names that each linker leaves out.

[The Lean linker](pe-linker.md) is tested when `LEAN_PATH` names a directory with
`PeLinkMain`, as it does in `scripts/check-lean-formats.py`. `--lean PATH` tests another
build of it.

It takes about two minutes after the build, and CI runs it in the `formats`
job. It needs Clang, the LLVM tools, MinGW-w64 with both thread models, the Rust targets
`x86_64-pc-windows-gnu` and `x86_64-pc-windows-msvc`, and Wine
with its 32-bit side. A missing tool is an error.

## ARM64

Cases that end in `-arm64` need `qemu-aarch64-static` too, from the package `qemu-user-static`.
[A script](../scripts/arm64_windows.py) fetches the other tools, 160 MB, into the target directory: LLVM-MinGW to
compile, and Debian's ARM64 Wine 10, which runs under QEMU. It can also run any program:

```sh
python3 scripts/arm64_windows.py hello.exe
```

Ubuntu's ARM64 Wine 9 is no use, since functions with variable arguments get wrong values. Wine 10 loops
when it unwinds signed return addresses, so QEMU emulates a processor without them.
No GNU ld here writes ARM64, so only LLD, Bald and Lean are compared.

## How a program is linked

The driver prints its link command with `-###`, and every linker gets those
exact words. For a command from `clang -fuse-ld=lld`, Bald and the Lean linker
run as `ld.lld` or `lld-link`. For one from `gcc` they run as `ld`, since that is
the program `gcc` would call. LLD is the pinned toolchain's.
`rustc` calls the test itself as its linker, which records the arguments and
keeps the temporary files they name.

Bald links each program twice, with its plain and its incremental layout.

`--keep DIR` leaves the objects in `DIR/CASE` and each linker's files in
`DIR/CASE/LINKER`. `links.json` there holds the commands. Run them from that
directory with a linker in place of the first word. Checkers can read
every `.exe` and `.dll` below `DIR`.

## What the programs cover

| Cases | Contents |
| --- | --- |
| `bare*` | No C runtime, on each machine: import slots and thunks, base relocations, COMDATs, `$` section order, weak symbols. Also in MSVC style, with short import records, `/alternatename` and a DLL |
| `hello*` | The C runtime on each machine: startup, constructors, `--gc-sections`, `-s`, debug information, a fixed base |
| `wide*` | `-municode` and `-mwindows` |
| `archives*` | Groups, common and weak symbols, a member that must not be loaded |
| `weak-calls*` | GCC's direct calls and jumps to a weak function, behind a test of its address, with and without a definition |
| `dll*` | Exported code and data, automatic imports and exports, `.def` files with ordinals and forwarders, delayed loading, two DLLs with the same base |
| `threads*` | The thread-local directory and its callbacks |
| `structured` | `__try`, `__except` and `__finally`, with unwinding |
| `frames` | A stack walk and an exception through frames with saved vectors, a frame register, a large allocation and a handler named in assembly. A vectored handler that resumes |
| `throws*` | Templates that throw in two files, nested and kept exceptions, half-built objects, frames of the C library (only on x64, as i386 has no rows for them), `terminate`. Also Clang's objects with GCC's static library |
| `cxx-msvc*` | C++ exceptions and `__try` in Microsoft's ABI, also with `.pdata` and `.rdata` merged either way |
| `resources*` | Numbered and named resources and strings |
| `cxx*` | Streams, containers, destructor order, exceptions within a program and across a DLL, `std::thread` and `std::async`. On i386 the unwinder finds call frames by its own symbols and not through the headers |
| `microsoft*` | Microsoft's runtime: constructors and destructors, exceptions, `dynamic_cast`, static and thread-local variables with initializers |
| `rust-gnu*`, `rust-msvc*` | Much of `std`: threads, thread-locals with destructors, a caught panic, arguments, files, and names in a backtrace |

Each case also lists lines its output must contain, so that linkers which
agree on a wrong answer still fail.

## Limits

- Running a program does not check every table. Clearing an image's
  directory entry for exports, exceptions, base relocations or TLS makes programs fail.
  Clearing the one for delayed imports does not, because the helper
  finds its data without it. Streams 15 and 16 check the tables themselves.
- Wine 9 aligns thread-local blocks to 16 bytes at most, and to 8 on i386, so the test
  asks for no more.
- LLD rejects the `cxx*-i386` programs. Every object that includes `<iostream>` names
  `_ZSt21ios_base_library_initv`, which GCC's i386 library spells with another
  underscore. No relocation uses it, so GNU ld ignores it. Bald does as well when
  called `ld`, and reports it as LLD does when called `ld.lld`.
- MinGW GCC turns an undefined weak symbol that a file never calls into an ordinary undefined one, so
  only Clang's `archives` case has one.
- Wine 9 gives `_exception_code()` as 0 inside an `__except` block, so programs save it in the filter.
- Microsoft's libraries may not be passed on, so
  [pe_msvc_libraries.py](../verification/pe_msvc_libraries.py) makes others with their names. The import
  libraries offer what Wine's DLLs export, and `pe_link_real` replaces the static part. Programs that
  need Microsoft's headers or its C++ library are therefore missing.
- The Rust and Microsoft programs are only for x64.
