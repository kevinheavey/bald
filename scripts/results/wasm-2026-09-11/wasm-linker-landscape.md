# WebAssembly linker competition, checked 2026-09-12

There are meaningful alternatives to LLVM's `wasm-ld`: Wild has an active
experimental Wasm port, and Zig has an in-house linker. Neither should be
ranked by ELF/Mach-O benchmarks or by timings of rejected link commands.
This is a focused survey of native object/archive-to-core-module linkers,
not proof that every implementation worldwide has been found.

## LLVM LLD

[`wasm-ld`](https://lld.llvm.org/WebAssembly.html) is the LLVM WebAssembly
linker. The installed Emscripten and WASI SDKs use LLVM 22. Their exact versions
are appropriate production-toolchain baselines, but are not the newest LLVM.
[LLVM 23 release notes](https://releases.llvm.org/23.1.0/tools/lld/docs/ReleaseNotes.html)
and the [release list](https://github.com/llvm/llvm-project/releases) establish
the newer line; latest stable at inspection was 23.1.1, released September 8.
For a contemporary second comparison we acquired the official
[LLVM apt repository](https://apt.llvm.org/)'s September 10 LLVM 23.1.2 snapshot,
commit `069ef0e7cb36`, extracting its packages locally without installing or
changing system toolchains. It is labeled as that snapshot, not 23.1.1 stable.

## Wild: the most relevant new speed competitor

[Wild 0.10.0](https://github.com/wild-linker/wild/releases/tag/0.10.0), released
August 4, includes experimental Wasm work. Current development continues in
the [Wasm driver](https://github.com/wild-linker/wild/blob/ef1b7080fdcc61bc6557ab1ab4f01937b57947ae/libwild/src/args/wasm.rs).
The benchmark configuration also contains a
[ripgrep-wasm case](https://github.com/wild-linker/wild/blob/ef1b7080fdcc61bc6557ab1ab4f01937b57947ae/benchmarks/ryzen-9955hx.toml).
That identifies relevant performance work, not a measured ranking against Bald.

We tested the official Linux x86-64 GNU 0.10.0 binary and a locked release build
of `ef1b7080fdcc61bc6557ab1ab4f01937b57947ae`. Select the Wasm driver with
`-flavor wasm` and `WILD_EXPERIMENTAL_PLATFORMS=1`. Timed runs use `--no-fork`
to include the actual link in process lifetime. No competitor sources were edited.

Both versions pass the captured WASI zlib application's runtime check. Neither
accepts the exact commands for the other twelve configurations in this survey.
Current-head diagnostics include unsupported Emscripten options such as
`--strip-debug`, `--export-table`, `--initial-heap`, `--table-base` and
`--global-base`; unsupported wasm64; and unimplemented Wasm tag imports on
WASI Lua. The Rust command is rejected for `--strip-debug`. The LTO command
also rejects `--thinlto-jobs`. These are specific observed gaps, not a claim
that every program in those ecosystems fails.

Passing a runtime fixture alone is insufficient for output-policy equivalence.
On zlib, Wild silently omits the `.debug_*` sections retained by Bald and LLD.
The initial timing therefore does not establish an equivalent-work win. A
separate explicit no-debug, stack-first, unmerged-data profile checks a useful
shared subset: all three outputs run, none contains debug sections, and Bald
and current Wild are close. Wild is worth tracking, not dismissing.

## Zig, zwld and zld/bold

Zig's [0.11 release notes](https://ziglang.org/download/0.11.0/release-notes.html#WASM-Modules)
document its independent Wasm linker and explicit non-LLD selection. In the
current official Zig 0.16.0 binary, `zig build-exe -fno-lld` still selects that
implementation. Its compiler-oriented command line and caching require care:
`zig cc` is not evidence of using a different linker, and a cache hit is not a
fresh link. [Current release](https://ziglang.org/download/0.16.0/release-notes.html).

We downloaded the official 0.16.0 Linux archive and verified its published
SHA-256. An object-only probe supplied our captured zlib objects and explicit
SDK libc, avoiding Zig's implicit libc/startup compilation. After declaring
the input-required target features, the in-house linker rejected the archive
with `MissingTableName`, alongside unimplemented element-section warnings.
There is no valid timing result for this case. This is a compatibility result
for these LLVM 22 inputs, not a statement about all Zig applications.

[`zwld`](https://github.com/Luukdegram/zwld) is archived; its author directs
development to Zig and zld. The old zld URL now redirects to bold, whose
[current README](https://codeberg.org/kubkon/bold/src/branch/main/README.md)
describes an Apple-system-linker replacement. Its Mach-O timings must not be
presented as Wasm results or counted as another active Wasm speed contender.

## Not comparable alternatives

- [Mold's current target list](https://github.com/rui314/mold#readme) lists
  native-machine architectures, not Wasm. Its published Unix-linker speedups
  do not answer this question.
- [`wasm-component-ld`](https://github.com/bytecodealliance/wasm-component-ld)
  invokes LLVM `wasm-ld` and then componentizes its output. It is not an
  independent faster replacement for the core-module link stage.
- Runtime import-binding APIs called "Linker" and Wasm optimizers address
  different stages; they are not object/archive linkers in this comparison.

## Consequence

Maintain three distinct questions: compatibility, fresh-link latency, and
output quality/metadata policy. Compare the installed SDK LLD and contemporary
LLVM separately, and include Wild wherever the required contract is supported.
The evidence does not justify "world's fastest WebAssembly linker." It does
justify measuring actual competitors instead of only older Bald revisions.
