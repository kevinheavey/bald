# Large Mach-O programs

`scripts/difftest-macho-apps.py` links real C, C++, Objective-C, Swift and
Rust programs with Bald and the pinned LLD on Linux. The proved
[image](macho-image-check.md) and [runtime](macho-runtime.md) checkers read
both files, and the script compares their reports: libraries, imports, exports,
initializers, thread-locals and the unwind rows of each named function.

```sh
scripts/difftest-macho-apps.py WORK                        # all but bald-1.0.0-debug
scripts/difftest-macho-apps.py WORK ninja-x86_64 --variant icf
scripts/verify-macho-apps.py WORK                          # on a Mac: also run the programs
```

| | Programs |
| --- | --- |
| arm64, from [captured links](../scripts/README.md#mach-o-captures) | clang, lld, opt, `libLLVM.dylib`, two tblgens, swift-format, debug and release builds of ripgrep, ruff, typst and rust-analyzer, and a debug build of Bald with LLVM. Seven small programs cover Objective-C, Swift, threads and C libraries. |
| x86-64, built from pinned sources by `macho_app_sources.py` | Lua as a program and a dylib, SQLite, zstd, ninja, Binaryen's wasm-opt, ripgrep, fd |

Each is linked seven ways: `plain`, `icf`, `dead`, `opcodes` (without chained
fixups), `all-load`, `stripped` and `eh-frame` (all DWARF frames kept).

No Apple file is needed. The script writes stub libraries that export whatever
LLD reports as undefined. They only stand in for names, so these programs
cannot run. The Mac script links against the real SDK, gives each program
some work and compares the output with that of Apple's ld and LLD.

## Differences that are not bugs

The script ignores these:

- LLD can take another copy of a weak function that several objects define,
  since the linkers load archive members in different orders.
- Like Apple's linker, Bald keeps all the code of an object whose sections cannot be
  divided. LLD strips it.
- Bald does not export Rust's mangled names from programs.
- LLD imports `dyld_stub_binder` for lazy binding, which Bald does not use.
- With `-all_load`, LLD can list a function twice in `__unwind_info`, the
  second time without unwind information. The checker rejects LLD's
  files for seven programs for this
  ([LLVM #216154](https://github.com/llvm/llvm-project/issues/216154)). Bald's
  files pass, and the script prints `ok alone`.
- With `--icf=all`, LLD folds functions that call different weak exports.
  dyld could replace those one by one, so Bald does not.

## Results

On 2026-12-23, all 32 programs were linked each way on four cores, twice, in
an hour each time. The second time used Bald at `b0bf5c92d1` and found nothing new.
The checkers accepted all 224 files from Bald, and their reports agreed with
LLD's wherever LLD's file was accepted too. The largest is the debug build of
Bald (585 MiB from LLD, 490 MiB from Bald). It takes two minutes and 7 GiB of
memory to check.

On the same day 23 of the programs ran on a Mac in every variant but `all-load`
and `eh-frame`, in ten minutes. Each printed the same whichever linker made it.

What the runs found:

- **Bald:** a function folded by `--icf` kept its own frame in `__eh_frame`,
  so one address had two frames that could name different exception tables. ninja
  showed this. Fixed, with a test in `icf_plain_compact_unwind.rs`.
- **Checker:** it rejected Bald's debug build, from both linkers. Frames beyond
  16 MiB of `__eh_frame` [share rows](macho-runtime.md#unwinding), which it did not expect.
- **Checker:** the search for each row's frame took quadratic time, and did
  not finish on rust-analyzer's debug build. It now bisects.

The `formats` job of `lean-proofs.yml` runs Lua and ninja three ways, which takes about a
minute. The `apps` job of `macho-programs.yml` runs the programs on a Mac
every night, or by hand with the input `apps` set to `all` or to some names.
