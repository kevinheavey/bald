# Developer scripts

Use [uv](https://docs.astral.sh/uv/) for Python tooling:
`uv run --script scripts/NAME.py`. `uv.toml` sets the oldest supported uv and `.python-version` pins the
interpreter; `scripts/setup.sh` provisions them. Scripts call one
another by `scripts/<name>` paths, so the directory stays flat; new scripts
should join an existing prefix family (`bench-*`, `difftest-*`, `fuzz-*`,
`verify-*`, `test-*`, `pgo-*`, ...) and reuse its shared helpers.

On macOS, install `brew install llvm node make binutils` and put
`~/.cargo/bin`, `$(brew --prefix llvm)/bin` and (appended)
`$(brew --prefix binutils)/bin` on `PATH`. The Make quoting tests prefer
Homebrew's `gmake`: Apple's GNU Make 3.81 does not unquote colons in
prerequisites. ELF tests that execute Linux syscalls need a Linux host.

Linux test toolchains: the pinned Rust toolchain supplies LLD 23.1.5 for
reference comparisons; Clang/LLVM 18 the LTO SDK and profiling runtime;
Clang/LLVM 22 a few fixtures (LoongArch PCADD, authenticated-pointer
assembly, CFGuard). Exact GNU script-layout comparisons need binutils 2.44:
Ubuntu 24.04's `ld` 2.42 has different layout rules.
`scripts/provision-test-env.sh` provisions these, and
`scripts/nightly.sh OUT suite llvm22` selects the right tools per stage.

## Main entry points

Each script's `--help` (or docstring) has its options.

| Task | Command | Notes |
| --- | --- | --- |
| Check a library release | `uv run --script scripts/publish-crate.py CRATE` | See [below](#publishing-a-crate). |
| Run the checks AGENTS.md requires before a commit | `scripts/check-before-commit.sh [--lean-only \| --quick \| --parallel-release] [--test TARGET] [-p CRATE]` | The default adds release Clippy, proof probes and compiling the new mutants of the Lean catalogs (`scripts/check-mutants.py`) to the repository checks. For a warm build, `--parallel-release` overlaps Clippy and the proof probes with the repository checks. It waits for the build even if a guard fails. Use `--lean-only` for staged Lean sources under `verification/` and `--quick` for integration. Verify affected Lean modules separately. Both test options repeat and use the `ci-test` profile. |
| Audit proof coverage | `scripts/check-proof-plan.sh` | Check the [roadmap](../clanker-docs/proof-roadmap.md), CLI evidence and native fault catalog. See [affected proofs](#finding-affected-proofs) for the Lean commands. |
| Run several focused bald integration targets | `scripts/test-focused.py elf_gc_icf_merging=gc_pipeline_small_members elf_options_output=print_gc_sections -- --nocapture` | One locked `ci-test` build per call. Use each literal target once, with an optional substring filter. Arguments after `--` go to every harness. |
| Free disk held by superseded builds | `uv run --script scripts/clean-stale-builds.py [--delete] -- cargo test --profile ci-test --workspace --no-run` | Cargo keeps every build of a crate in `target/<profile>/build/<package>/<hash>/` and never removes old ones; a long session can leave tens of GB. Runs the given Cargo command with JSON output and reports, or with `--delete` removes, the units in its profiles that it did not use and that were not built in the last `--keep-hours` (default 24). Skips a profile while another Cargo process holds its lock. A unit another command needs is rebuilt when that command next runs. |
| Validate a change | `scripts/test-all.sh` | Needs `cargo-nextest` (`scripts/setup.sh` installs the release CI pins). Lists tests that skip-passed (`scripts/test-skip-census.py` reads nextest's JUnit report); `BALD_SKIP_ALLOWLIST=FILE` makes a skip that no line of FILE matches an error. `--full` adds differential, fuzz, soak, self-host and corpus runs. |
| Check ELF relinks with production defaults | `cargo test --locked -p bald --test incremental_elf -- --ignored production_defaults::` | Linux x86-64. The workspace CI linker shard runs these separately. Compiler subprocesses clear both test overrides, `BALD_CACHE` and `BALD_INCREMENTAL`. The tests check layout selection, cache reuse and output through adaptive backoff. |
| Run the [Rust compiler corpus](#generated-rust-compiler-corpus) | `cargo test -p bald --test compiler_corpus -- --corpus FILE` | Lists and replays individual GCC and LLVM tests from a verified local bundle. Use `--list` without the bundle. |
| Run [compiler execution tests](#compiler-execution-tests) | `uv run --script scripts/difftest-compiler-corpus.py WORK` | Runs 24 GCC C++ compatibility and four LLVM MultiSource programs through six ELF link configurations with the pinned LLD and Bald. Supports offline reruns and individual cases. |
| Run the [expanded compiler suites](#expanded-compiler-suites) | `uv run --script scripts/difftest-compiler-expanded.py WORK --suite torture` | Discovers GCC torture, C and C++ execution/link, compatibility and LTO cases, plus LLVM SingleSource and MultiSource. Replays reference passes with Bald. |
| Run the `bald` package's tests fast | `cargo nextest run --release -p bald` | About 2.5 min on 96 CPUs, against over an hour for `cargo test`: nextest runs every test of every binary in one pool. `.config/nextest.toml` bounds Wine tests to 12 at a time (each slot keeps a Wine prefix in `target/tmp/bald-wine`, about 1.2 GB a slot), serializes the scale tests and retries the few that expect a patch on a loaded machine. |
| Find copied code | `uv run --script scripts/check-duplicates.py` | First run `npm ci --prefix scripts --ignore-scripts --no-audit --no-fund`. Matches are review candidates: test oracles deliberately reimplement behaviour, and sharing code with production would weaken them. Compare `findings.json`, not the native reports (they hold timestamps and absolute paths). |
| Find fixed and correlated parameters | `dejasu` | Run from the Bald workspace root. See [Fixed parameter audit](#fixed-parameter-audit). |
| Prepare a Linux cloud agent | `scripts/setup.sh` | Steps run concurrently so the cloud environment cache (which needs setup to finish in about five minutes) applies. Installs the Lean pinned in `lean-toolchain` (`scripts/install-lean.sh`), but not Aeneas or mathlib, which `scripts/setup-aeneas.sh ~/aeneas` builds in about 20 minutes. `BALD_SETUP_BENCH=1` also builds the reference linkers and benchmark workloads. |
| Start a prepared cloud environment | `bash /workspace/bald/scripts/setup-cloud-bench.sh` | Warm the validation tools. See [cloud validation](#cloud-validation) for extended coverage. |
| Refresh the compact cloud benchmark snapshot | `bash scripts/setup-cloud-bench.sh --bench` | Build three release linkers and validate 14 workloads at one and four threads. See [snapshot requirements](#compact-cloud-benchmark-snapshot). |
| Prepare a Windows host | `scripts/setup-windows.ps1` | See [Native Windows bootstrap](#native-windows-bootstrap). |
| Compare native PE linkers | `scripts/bench-pe.ps1` | Candidate/baseline Bald, RAD, LLD and MSVC link. |
| Build the release linker | `scripts/build-release.sh` | Plain release build; PGO is off (see [pgo/README.md](../pgo/README.md)). |
| Build a separate LLVM LTO helper | `cargo run --locked -p bald-lto-build -- --install-dir target/release` | Only for packaging or another SDK. |
| Check linkers installed by Cargo | `BALD_TEST_INSTALLED_LINKERS=/path/to/bin cargo test --locked -p bald-test-support-drivers --test installed_linkers -- --ignored` | Links from a temporary directory. Set `BALD_TEST_INSTALLED_LTO=llvm` for LLVM LTO, or `disabled` for builds without LTO. The default runs GCC LTO. |
| Check standalone format binaries | `BALD_TEST_RELEASE_DIR=target/release cargo test --locked -p bald-test-support-python --test standalone_formats -- --ignored` | Build all five binaries first. Requires Clang and tar. Run `cargo test --locked -p bald-test-support-base --test standalone_dependencies -- --ignored` for package dependency isolation. |
| Check ELF version bytes against GNU and LLD | `cargo test --locked -p bald-test-support-python --test elf_version_bytes byte_version_references -- --ignored` | See [ELF version bytes](#elf-version-bytes) for candidate and retained-link checks. |
| Compare native CTF links with GNU | `cargo test --locked -p bald --test elf_debug_unwind native_ctf_ -- --nocapture` | See [Native CTF differential tests](#native-ctf-differential-tests) for toolchain and artifact options. |
| Survey CLI contracts across drivers | `cargo run --release -p bald-test-support-cli-audit -- target/release --work /tmp/bald-cli-audit` | Collects all findings; the work directory must be new and outside the checkout. See [CLI audit](#cli-audit). |
| Build a reference linker | `scripts/build-reference-linker.sh wild\|mold` | Plain release build, so neither side uses PGO. |
| Gate performance | `scripts/perf-gate.sh [--synthetic-only] CONTROL_BINARY` | Needs the benchmark corpus, except with `--synthetic-only`, which runs only the generated 2000-input rows (cold, and a warm relink with explicit `--cache`) at a 0.05% tolerance. |
| Measure Wasm final links | `scripts/bench-wasm-final.py` | |
| Profile Wasm runtime costs | `scripts/profile-wasm-runtime.py` | |
| Screen or confirm wall-time changes | `target/release/bald-bench screen\|confirm PLAN REPORT ...` | See [usage](bench-replicas.md). |
| Mach-O scorecard | `scripts/bench-macho-captures.py --bald target/release/bald` | Fetches the captures; see [Mach-O captures](#mach-o-captures). |
| Mach-O unwind workload | `scripts/generate-macho-unwind-corpus.py OUTPUT` | |
| Captured-app corpus | `scripts/bench-captured-apps.py` | |
| Recheck Bald on Gentoo's links | `scripts/gentoo-corpus/relink.py` | See [its guide](gentoo-corpus/README.md#recheck-with-a-new-bald). |
| Complete application corpus | `scripts/bench-corpus.py` | |
| Large C++ inputs | `scripts/prepare-large-cpp-corpus.py`, `scripts/bench-large-cpp.py` | See [BENCHMARKS.md](../clanker-docs/BENCHMARKS.md#large-c-corpus). |
| Measure the Rust compiler link | `scripts/bench-rustc.py build\|replay\|save` | See [Rust compiler link](#rust-compiler-link). |
| Record the Zed, Bevy and Mold debug links | `scripts/bench-apps.py build\|save` | See [Application links](#application-links). |
| Isolate one link cost synthetically | `scripts/bench-synth.py gen\|run` | See [Synthetic links](#synthetic-links). |
| Find which link feature Bald handles badly | `scripts/bench-ladder.py gen\|run` | See [Ladder links](#ladder-links). |
| Replay a whole build's links | `scripts/bench-build.py build\|save\|run` | See [Whole-build links](#whole-build-links). |
| ARM64 smoke runtime | `scripts/fetch-arm64-runtime.sh DIR` | For `bench-large-cpp.py --arm64-runtime DIR`. |
| Qualify a build on one host | `scripts/bench-qualify.sh OUT BALD MOLD INPUTS REFERENCE` | |
| Diagnose a candidate on large C++ | `scripts/bench-article.py` | |
| Cross-target ELF screens | `scripts/generate-cross-elf-corpus.py`, `scripts/bench-cross-elf.py` | |
| Compare two Bald builds over every kind of link | `scripts/bench-compare.py gen DIR`, then `run --base OLD --new NEW --result R.json DIR/*` | Cold, null, edited and full links for ELF, Mach-O, PE and Wasm: instruction, system call and page fault counts, bytes read and written, memory and sizes, which hold on a noisy machine, and interleaved wall time against a control, which needs a quiet one. |
| Compare two commits of Bald on this machine | `scripts/bench-compare.py versions` | One command, nothing prepared: builds both (default `c54505df23` and `main`) in a clone of its own, generates five PE and MinGW workloads and prints the time and peak memory of their full links. Needs only Clang besides what builds Bald. |
| ELF options, partial links and GNU mode | `scripts/bench-elf-options.py --inputs DIR --bald base=OLD --bald new=NEW --rival mold=MOLD` | One change at a time over the Mold README links, which the suites above never time: each case's cost over the plain link, any rival that is faster, and any difference from the base build. `bench-qualify.sh` runs it; add an option there when it gets work of its own. |
| Other ELF architectures | `scripts/bench-cross-arch.py prepare --directory D`, then `run --directory D --arms ARMS.json --output R.json` | CMake for i386, ARM, ppc32, ppc64, ppc64le, s390x, LoongArch, m68k, SPARC64 and SH-4, timed in a Debian container (needs Docker); `prepare` fetches the published captures (1.9 GB) unless `--build`, and `pack` stages them for `artifacts.py publish`; see [BENCHMARKS.md](../clanker-docs/BENCHMARKS.md#other-elf-architectures). |
| Mach-O and PE links on Linux | `scripts/prepare-linux-cross.py WORK`, then `scripts/bench-linux-cross.py WORK/* --result R.json` | Synthetic dylibs/DLLs, ripgrep cross-compiled to arm64 macOS (stub libSystem, no SDK) and MinGW x86-64, seven real macOS links fetched from `captures-macos-arm64` (see [SDK-free Mach-O workloads](#sdk-free-mach-o-workloads)), and MSVC-target SQLite and zstd built against Wine's runtime libraries (no Microsoft files). Each workload is a self-contained directory; replays against the pinned LLD and checks exports/imports, without running the output. |
| Mach-O and PE edit loops on Linux | `scripts/bench-linux-cross-relink.py WORK --result R.json` | Rebuilds ripgrep from WORK's source through cumulative edits (release and dev) and times each relink with Bald's default, `--incremental`, `--no-incremental` and the reference LLD; see [BENCHMARKS.md](../clanker-docs/BENCHMARKS.md#cross-link-edit-loops-on-linux). |
| Synthetic benchmark | `scripts/bench.sh` | |
| Section-ordering effects | `scripts/bench-section-ordering.py` | |
| Real linked programs | `scripts/corpus-check.sh` | |
| Differential fuzzing | `scripts/difftest.py` | |
| Wasm symbol resolution against wasm-ld | `uv run --script scripts/difftest-wasm-resolution.py --seeds 1-1200 --work DIR --clang PATH` | Generated multi-unit C/C++ programs mixing signatures, weak/hidden, import and export names, LTO and native objects, archives, `--start-lib`, `--whole-archive`, `--wrap`, `-u` and the main output kinds. Compares exit status, imports and exports and each `use_*` export's behaviour under Node. Findings stay in `DIR/seed-N` with `replay.sh`; `--reduce SEED --work DIR` shrinks one. wasm-ld crashes, modules it writes that do not validate, and its refusals of relocations against undefined symbols are counted, not reported. Needs clang with the wasm32 target (22 or newer), llvm-ar and node. |
| Firmware projects against their own linker | `scripts/difftest-firmware-ld.py` in place of a toolchain's `ld` | Links with the reference and with Bald at each link of a project's build, compares addresses, load addresses, symbols, bytes and output, and logs the differences. `--compare A B` compares two images. See [firmware-corpus.md](../clanker-docs/firmware-corpus.md). |
| Real Wasm programs against wasm-ld and the Lean checkers | `uv run --script scripts/difftest-wasm-projects.py WORK [--only EXPRESSION]` | Builds about 25 pinned C, C++ and Rust projects for WASI, Emscripten and no system, links each again with LLD and Bald in five variants, checks and compares both files and runs them. See [wasm-projects.md](../clanker-docs/wasm-projects.md). |
| Every link of a real Wasm build, against the toolchain's `wasm-ld` | `scripts/wasm-ld-compare.py` in place of `wasm-ld` | Links with both, keeps Bald's file and records how the modules differ. See [wasm-toolchains.md](../clanker-docs/wasm-toolchains.md). |
| PE symbol resolution against lld-link and GNU ld | `uv run --script scripts/difftest-pe-resolution.py --work DIR` | Generated objects that disagree about a few names (strong, weak, COMDAT, common and absolute definitions, weak references), libraries and random options, on x64, i386 and ARM64, in ARM64EC and x64 images, and as full-LTO and ThinLTO bitcode. Compares success, what each use of a name reaches, the definitions every section holds and exports. The `relink-*` modes edit those objects across a chain of incremental relinks and compare each with Bald's full link. Without `--mode` all run, in about a minute. Findings stay in `DIR/MODE/seed-N`; `--mode MODE --reduce SEED --work DIR` shrinks one. Needs clang and llvm-ar, and GNU as and ld for MinGW for the gnu modes; modes without their tools are skipped. |
| Large real PE programs | `uv run --script scripts/hunt-pe-programs.py WORK [NAME ...]` | Links LLVM, Godot, Blender, O3DE and smaller programs with the pinned LLD and Bald, runs the Lean checker on each file, and compares the two files and what the programs print under Wine. See [pe-real-programs.md](../clanker-docs/pe-real-programs.md). |
| [Runtime differential fuzzing](#runtime-differential-fuzzing) | `uv run --script scripts/difftest-elf-runtime.py [WORK]` | Generated programs linked by GNU ld, LLD and both Bald personalities, run under qemu-user. |
| Check links of large Mach-O programs | `scripts/difftest-macho-apps.py WORK [CASE ...] [--variant NAME ...]` | Links the published captures and programs built from source with Bald and the pinned ld64.lld, on Linux, and compares what the proved image checkers report. Needs clang. See [large Mach-O programs](../clanker-docs/macho-apps.md). |
| Run large Mach-O programs | `scripts/verify-macho-apps.py WORK [CASE ...]` (macOS) | The same programs linked against the real SDK by Apple `ld` as well, and given some work. |
| Mach-O runtime differential fuzzing | `uv run --script scripts/difftest-macho-runtime.py [--count N] [--cpp] [--eh]` | Generated C or C++ programs (throwing ones with `--eh`), arm64 and x86_64, linked by Bald and the pinned ld64.lld in about twenty variants (dead-stripping, ICF, opcode fixups, dylibs, archives, `-r`, option mixes) and run under `macho_dyld_emulator.py`. Needs only clang. With `--checkers DIR`, the proven checkers also read each image. |
| Mach-O option fuzzing | `uv run --script scripts/fuzz-macho-options.py --checkers DIR [--start N] [--count N] [--seconds N]` | Random options, archives, dylibs and bundles. The proven checkers read each image and compare it with ld64.lld's, and the programs run under the emulator. See [clanker-docs/macho-fuzzing.md](../clanker-docs/macho-fuzzing.md). |
| LLVM's YAML parser | `scripts/difftest-llvm-yaml.py --compare`, or without it to rewrite `crates/bald-llvm-yaml/tests/llvm/cases.jsonl` | Needs clang++ and LLVM's libraries (`--llvm-config llvm-config-18`). |
| GNU gold's suite | `scripts/difftest-gold-testsuite.py WORK --expect scripts/expectations/gold-testsuite/bald-passes.txt --semantic-expect scripts/expectations/gold-testsuite/semantic-passes.txt` | Needs GCC/G++, make, bison, flex, texinfo, zlib headers, llvm-dwarfdump and GDB. |
| Apple's ld64 suite | `scripts/difftest-ld64-testsuite.py WORK --mode native --report-only` (macOS) or `--mode cross --expect scripts/expectations/ld64-cross/bald-passes.txt --assertions-expect scripts/expectations/ld64-cross/bald-assertions.txt` (Linux) | Cross mode uses pinned LLD as reference and does not claim the Apple Makefiles pass. |
| RAD Linker's PE/COFF suite | `cargo test --locked -p bald --test pe_rad` | Builds COFF fixtures in Rust and tests Bald directly. The `kernel32` loader check runs on x86-64 Windows and on x86-64 hosts with Wine on `PATH`. [Historical C suite results under Wine](rad-wine.md). |
| Read Bald debug output with RAD | `cargo test --locked -p bald-test-support-drivers --test rad_reader rad_reads_elf -- --ignored` | Set `BALD_RAD_BINARY`, `BALD_RAD_READER`, and `BALD_RAD_WORK`. Select `rad_reads_pdb` for PE. The [RAD debugger compatibility workflow](../.github/workflows/deep-rad.yml) checks ELF on Linux and PDB on Windows. |
| LLD's lit suite | `scripts/difftest-lld-lit.py run --suite llvm-project/lld/test --work DIR`, then `report --work DIR` | Needs `llvm-23-tools`. |
| Check every output a test suite links | `BALD_INTERNAL_VERIFY_OUTPUT=$PWD/scripts/verify-output.py cargo test -p bald` | Checks ELF, Mach-O and PE outputs (`elf_verify.py`, `macho_verify.py`, `pe_verify.py`), and ELF outputs against their inputs (`elf_inputs.py`). `BALD_VERIFY_MACHO_LEAN=DIR` adds the proven Mach-O checkers. `BALD_VERIFY_LOG=FILE`, `BALD_VERIFY_SKIP=rule,...`. Only a build with the `test-hooks` feature reads the variable; `cargo test` turns it on. |
| Build the Rust correctness drivers | `cargo build --locked --profile ci-test -p bald-test-support-fuzz --examples` | The Rust driver names below refer to executables under `target/ci-test/examples/`. Run one with `--help` for its arguments. |
| Fuzz symbol resolution | `fuzz-symbolized-elf`, `fuzz-symbolized-pe`, `fuzz-symbolized-macho` | Compares outputs by what each relocated word resolves to, so different layouts compare equal. |
| Fuzz PE semantics | `fuzz-gc-semantic-pe`, `fuzz-icf-semantic-pe`, `fuzz-init-order-pe`, `fuzz-tls-semantic-pe`, `fuzz-unwind-semantic-pe` | Compare bald with the pinned lld-link on x64 and ARM64 and, for initializers and TLS, with GNU ld 2.44 on MinGW x64 (`BALD_REFERENCE_MINGW_LD`). Models of GC, initializer order and TLS are checked against the reference first; images run under `pe-emulate.py`. C++ exception tables are compared symbolically off Windows; `--native` on Windows links the MSVC runtime and runs them. |
| Fuzz PDB contents | `fuzz-pdb-semantic-pe` | Links random C++ programs, mixing objects with full, line-only and no CodeView, with the pinned lld-link and bald under `/debug` and each `/opt:ref`/`/opt:icf` choice. Compares what a debugger reads whatever the layout: each procedure's size and the `llvm-symbolizer` line of every byte it covers, each data symbol's bytes, and that every global name resolves through the globals hash. Needs `llvm-pdbutil`, `llvm-symbolizer` and `llvm-readobj`. |
| Fuzz PE weak and absolute resolution | `fuzz-weak-resolution-pe` | Writes x64 objects directly, with weak externals of each search characteristic (weak defaults, chains, weak definitions), absolute, COMDAT and plain definitions, archive members and `/alternatename`, with and without `/opt:ref`. Compares with the pinned lld-link whether the link succeeds and what each referenced name resolves to. Needs no tools besides the reference LLD. |
| Fuzz PE links with random options | `fuzz-options-pe SECONDS SEED --checker PeLinkRuntimeReplay` | Random objects for x64, ARM64 and i386 and about 80 lld-link options. The Lean checkers must accept Bald's and LLD's images, which must agree. [More](../clanker-docs/pe-link-options.md) |
| Fuzz WebAssembly options | `fuzz-options-wasm` | Links random C++ and assembly programs under random option sets with the pinned wasm-ld and Bald, and compares what the modules need, offer and do. [What it covers and has found](../clanker-docs/wasm-option-fuzzing.md). Needs Node 24. |
| Fuzz linker-script layouts | `fuzz-script-exact`, then `--reduce WORK/c<seed> --symbol NAME` | Compares sections, symbols and exit status with LLD and GNU ld. About 1 case in 13 differs on purpose. GNU ld adds the section's address twice to a symbol set to `.` between sections and read inside one ([PR ld/32867](../clanker-docs/other-linkers-bugs.md)); it leaves a `PROVIDE` out that only the unused arm of `?:` reads. LLD reports "output file too large" or overlapping ranges where a section lies below the one before it, and keeps room for program headers it then drops. |
| Fuzz incremental relinks of static programs | `fuzz-incremental` | Cached links against scratch links after each edit: bytes on byte-preserving routes, `verify-output.py`, what the loader sees, where a debugger finds each function, and behaviour. |
| Fuzz incremental relinks of dynamic programs | `fuzz-incremental-dynamic` | As `fuzz-incremental`, for PIE executables that import from a shared library and hold thread-local data and function-pointer tables, built from plain objects or a rebuilt regular or thin archive with gcc or clang. Also checks that no function a full link keeps goes missing, `llvm-dwarfdump --verify`, and thread-local alignment. |
| Fuzz Lua incremental relinks | `fuzz-incremental-lua` | |
| Fuzz Mach-O and COFF inputs | `scripts/fuzz-link-inputs.py BALD OUT --seconds 600` | Use `-C overflow-checks=on -C debug-assertions=on` to catch silent wraparound. |
| Try every valued option with edge-case values | `scripts/verify-cli-edge-values.py --linker target/debug/bald [--grammar elf]` | Links a minimal object with each option from the spelling inventories and about forty awkward values (empty, signs, radix prefixes, 32/64-bit limits, separators, missing directories) under Bald and the reference (pinned LLD; GNU ld 2.44 from `BALD_REFERENCE_GNU_LD`/`BALD_REFERENCE_MINGW_LD`). Reports Bald crashes, links one side refuses, and differing PE header fields. Known deliberate differences are in `scripts/expectations/cli-edge-values.txt`. Takes about an hour on four cores. |
| Fuzz relinks after edits of a shared library | `scripts/fuzz-shared-library-relinks.py` | `--bald PATH`, with `--sessions`, `--steps`, `--seed`, `--damage` and `--race`. Each relink must give the bytes, status and messages of a clean link. |
| Mutation-fuzz input parsers | `scripts/fuzz.py`, `fuzz-semantic.py`, `fuzz-archive.py`, `fuzz-dso.py`, `fuzz-text.py` (ELF); `fuzz-macho.py`, `fuzz-macho-semantic.py`, `fuzz-coff.py` | Arguments `[seconds] [random-seed]`. They test `target/release/bald` unless `--bald PATH` names another build, such as `bald-elf`. |
| Check Mach-O relocations | `scripts/verify-macho-relocs.py OUTPUT MAP` | Link with `-map MAP`. |
| Check PE relocations | `scripts/verify-coff-relocs.py IMAGE MAP [ARCHIVE...]` | Link with `/lldmap:MAP /demangle:no`. |
| Check relink crash recovery at every cache-write byte prefix | `BALD_TEST_LINKER=/path/to/bald cargo test --locked -p bald-test-support-drivers --test relink_crash_prefixes positional_cache_write_prefixes -- --ignored --nocapture` | Linux x86-64, dynamically linked Bald, `cc`, and COFF-capable Clang. Compares recovered ELF and PE/PDB outputs with clean links. |
| Check the ELF mapped-commit threshold and crash recovery | `BALD_TEST_LINKER=/path/to/bald cargo test --locked -p bald-test-support-drivers --test relink_crash_prefixes elf_mapped_commit_boundary -- --ignored --nocapture` | Build with `cargo build --locked --profile ci-test --no-default-features -p bald -p bald-fast-relink-commit --features bald-fast-relink-commit/mapped-crash-test`. On Linux x86-64 with `cc`, checks the 63-file positional control and every byte prefix of three selected stores in a 64-file mapped commit. |
| Validate ELF publications during cache commits | `TMPDIR=/dev/shm BALD_TEST_LINKER=/path/to/bald BALD_INTERNAL_TEST_VALIDATOR=/path/to/LinkReferenceCompare cargo test --locked -p bald-test-support-drivers --test relink_crash_prefixes -- --ignored elf_ --nocapture` | Use the mapped-test build above, the checker from `scripts/build-link-checkers.sh` and an executable non-OverlayFS temporary directory. Checks readers at each traced store, interrupted images, short writes, ENOSPC from `/dev/full`, restart and subsequent edits. |
| Check relinks against full links | `cargo test --locked -p bald-test-support-relink --test riscv_relaxation -- --ignored --nocapture`, `cargo test --locked -p bald-test-support-relink --test wasm_relink -- --ignored --nocapture` | Set `BALD_TEST_LINKER` to an absolute Bald path to override Cargo’s build. Set `BALD_RISCV_RELINK_FIRST_SEED`, `BALD_RISCV_RELINK_SEEDS`, and `BALD_RISCV_RELINK_CASES` to select cases. From a re-placed RISC-V image until the next full link, the test compares what the image and a scratch link print under `qemu-riscv64` rather than their bytes. The WebAssembly test uses the corresponding `BALD_WASM_RELINK_*` variables and accepts `BALD_WASM_RELINK_DIRECTORY` to keep outputs. Half its cases name units like rustc's codegen units (`*.rcgu.o`, always `--incremental`) so Bald re-places them; a re-placed image, until the next full link, must match the scratch link's imports, exports, target features, producers and function names (it may also name the dead functions it keeps) and `run()` result rather than its bytes. |
| Check output determinism | `cargo test --release -p bald --test determinism -- --nocapture` | `BALD_DETERMINISM_LONG=1` for the long run, `BALD_DETERMINISM_KEEP=1` keeps case directories. |
| Fuzz relinks | `BALD_RELINK_FUZZ_STEPS=40 cargo test --profile ci-test -p bald --test elf_relink_fuzz` (also `pe_` and `macho_relink_fuzz`; WebAssembly's are `--test incremental_relinks wasm_relink_fuzzing`) | See [Relink fuzzing](#relink-fuzzing). |
| Incremental fallback coverage | `BALD_TEST_LINKER=target/ci-test/bald BALD_TEST_FALLBACK_WORK=/tmp/bald-fallbacks cargo test --locked -p bald-test-support-python --test incremental_fallbacks -- --ignored --nocapture` | See [Incremental fallback matrix](#incremental-fallback-matrix) for case selection and policy checks. |
| Run a PE program without Windows | `uv run --managed-python --script scripts/pe-emulate.py IMAGE [--relocate]` | Unicorn with a stand-in kernel32/msvcrt. |
| Run a Mach-O program without macOS | `python3 scripts/macho_dyld_emulator.py arm64\|x86_64 EXE [DYLIB...]` | Unicorn with a small dyld (chained and opcode fixups, weak coalescing, TLVs, initializers) and a stand-in libSystem. |
| Fuzz PE `/incremental` by behaviour | `fuzz-pe-relink-behavior --arch x64\|arm64\|i386` | |
| Fuzz PE `/incremental` export edits | `fuzz-export-relink-pe [seconds] [seed] [--arch x64,arm64]` | Edits a four-object DLL's `/EXPORT` directives (aliases, ordinals, `NONAME`, `PRIVATE`, `DATA`, forwarders, repeats, reordering), `__declspec(dllexport)`, function bodies and which object defines a function. After each edit it links incrementally and from scratch, and compares the export tables (names, ordinals, forwarders, what each export returns or holds) and the import libraries byte for byte. Needs only clang. |
| Fuzz ARM64 PE branch thunks | `BALD_ARM64_BRANCH_SEEDS=5000 cargo test --release -p bald --test pe_arm64 arm64_random_branches` | Builds random COFF layouts in Rust and checks every B, BL, B.cond, CBZ and TBZ lands on its target, directly or through a thunk. No external tools. `BALD_ARM64_BRANCH_FIRST_SEED` picks the first seed; `BALD_ARM64_BRANCH_DIRECTORY` keeps the objects and images. |

The gold, ld64 and RAD runners rerun the reference on each invocation;
reference failures stay visible but are not Bald findings. Without `--expect`,
findings fail the run; `--report-only` surveys. Record a gate with
`--expect FILE --update` using the same test selection and architectures you
will check with.

## Focused integration tests

Keep the same checkout and Cargo target directory between edits. Batching
saves repeated Cargo workspace checks when filters differ across targets.
For example, to run just two named cases:

```sh
scripts/test-focused.py \
  elf_gc_icf_merging=print_gc_sections_commons::commons_are_reported_where_each_linker_reports_them \
  elf_options_output=textual_reports::print_gc_sections_reports_collected_commons -- --exact
```

Cargo builds all selected targets before running them in Cargo order. Use
`--no-fail-fast` before the targets to continue after a harness fails.
Different filters use a command-local Cargo runner for native tests. With
a custom target runner, use separate Cargo commands instead. As with
libtest, a filter matching zero tests succeeds. Run the usual pre-commit
checks separately.

## Compiler execution tests

For routine regression coverage, run the [Rust integration tests](../crates/bald/tests/elf_compiler_corpus.rs)
on x86-64 Linux with GCC, G++, ar and readelf installed.

```sh
cargo test -p bald --test elf_compiler_corpus
```

These tests build tiny local C and C++ fixtures in temporary directories.
They check that a partial GCC LTO link can be linked again and run, inspect
stack permissions requested by LTO output, and verify C++ cleanup during
exception unwinding across archive members. They need no upstream checkout,
network access for fixtures or reference linker.

Use the differential runners below to find new cases. For a reproducible
linker issue, reduce the program to the relevant translation units, record
the upstream test name in a Rust test and assert the observable behavior.
The runners invoke Bald as `ld.bfd` for GNU comparisons and as `ld.lld`
for LLD comparisons, including intermediate links.

### Generated Rust compiler corpus

Use [the Cargo test target](../crates/bald/tests/compiler_corpus/main.rs)
to replay the pinned GCC and LLVM suites. Its [catalog](../crates/bald/tests/compiler_corpus/cases.jsonl)
records the original source names, translation units, compiler and linker
options, expected action and any exclusion. Listing needs no corpus.
Ordinary `cargo test` runs leave these programs disabled.

```sh
cargo test -p bald --test compiler_corpus -- --list
cargo test -p bald --test compiler_corpus -- --list --suite compat
```

On x86-64 Linux, use GCC and G++ 14, GNU binutils, Clang 18 and the pinned
Rust toolchain. The LLVM cases also use Python 3, CMake, Ninja, lit and
psutil. Use a development machine where you can execute upstream tests.
Allow 12 GiB or more for temporary files, mainly for the GCC LTO archive
stress case. Set `TMPDIR` to an executable filesystem with enough space.

Put the [pinned source bundle](fixtures/compiler-corpus/sources.json) in
an external work directory if you have a copy. The preparation command
reuses that file or builds it once from the two SHA-256-verified upstream
archives (about 507 MiB combined). It needs GNU tar, zstd and curl.
Use `--offline` to require local inputs. The bundle is 76 MiB and contains
the upstream notices, sources, inputs and reference outputs.

```sh
work=/tmp/bald-compiler
bundle=$(uv run --script scripts/compiler-corpus.py prepare "$work")
# Run one program or a family with the system compilers.
cargo test -p bald --test compiler_corpus -- --corpus "$bundle" --exact g++.dg/lto/pr69589_0.C
cargo test -p bald --test compiler_corpus -- --corpus "$bundle" --suite compat
# Explore Clang code generation and garbage collection.
cargo test -p bald --test compiler_corpus -- --corpus "$bundle" --clang --opt 0 --gc g++.dg/compat/eh/
# Run all qualified cases with the LLVM test tools on PATH.
uv run --no-project --with cmake==3.31.10 --with ninja==1.13.2 --with lit==23.1.7 \
  --with psutil==7.2.2 cargo test -p bald --test compiler_corpus -- --corpus "$bundle"
```

The Rust harness verifies the archive before extracting it into a fresh
temporary directory. It builds each GCC program once and gives both linkers
the same objects, including archives and GCC plugin LTO inputs. Link-only
cases must produce an output through the selected linker. Execution cases
must match the expected status and reference output under the
[GCC execution checks](#gcc-execution-checks). For LLVM, Ninja builds
only the selected targets. Rust replays each recorded Clang link with Bald
and runs the original lit checks on both versions. The reference linker
determines Bald's personality. GCC plugin links use GNU mode and LLD
comparisons use LLD mode.

Of 10,325 cases, 9,682 are enabled on the GCC 14 and Clang 18 host.
The remaining 643 GCC cases are recorded individually in the catalog.

| Reason for exclusion | Cases |
| --- | ---: |
| Compilation failed | 378 |
| Reference link failed | 44 |
| Reference execution did not meet expectations | 219 |
| Reference output varied between runs | 1 |
| GCC 14 emitted a zero-byte `main` | 1 |

Use `--ignored` to select excluded cases or
`--include-ignored` to include them in a normal selection. They still need
to pass when run. See [the suite inventory](#expanded-compiler-suites) for
overlap between LLVM and GCC.

Filters are case-sensitive substrings, combined with OR. Use `--exact` for
full names, `--skip FILTER` to exclude names, and `--suite` for one of
`torture`, `dg`, `compat`, `lto` or `llvm`. The default is four workers
and a 240-second execution timeout. Set `--test-threads N` or
`--timeout SECONDS` to change these. `--clang` switches GCC fixtures to
Clang and LLD. `--opt 0|1|2|3|s` overrides the usual optimization level.
Compiler-specific options and language extensions can prevent an alternate
compiler from establishing a reference. The harness reports those cases as
unqualified. Both unqualified cases and Bald failures yield a nonzero exit.
Failed runs print a directory with logs and failing objects. `--keep`
retains successful cases too.

#### GCC execution checks

The default requires exit zero and byte-for-byte equality of combined stdout
and stderr. The [exception list](fixtures/compiler-corpus/gcc-expectations.json)
is shared by the survey and catalog generator. For GCC's `dg-shouldfail` tests,
both programs must produce the specified exit code or Unix signal (stored as
a negative number). A successful exit, a timeout or a different crash fails
the check. A target-specific `dg-xfail` does not authorize a failure.

Only listed programs use special output comparisons. Retained logs contain the raw output.

- AddressSanitizer tests require a single complete report of the expected kind.
  Compare the operation and byte count, ignoring addresses and backtraces.
- For UBSan reports with memory dumps, compare every runtime error and note
  including source locations, omitting the raw memory bytes.
- For addresses, number distinct pointers in order of appearance to preserve
  equality. Three tests print truncated pointers with `%x` and select just
  the address column. All surrounding text must still match.
- The atomic race must report the same 95 subtests in order, each with
  10,000 successful iterations and zero failures across its two outcomes.

#### GCC recipes

The [generator](compiler_gcc.py) selects language modes, groups mixed C and
C++ translation units, and adds libraries such as `-latomic` after the objects.
It omits CRC dump requests and padding warnings unsupported by GCC 14.
The programs still run their own checks. The harness does not evaluate
DejaGNU diagnostics or compiler dump assertions.

[Per-case options](fixtures/compiler-corpus/gcc-options.json) pin 98 programs
to `-O0` where GCC 14 misses the expected result at `-O2`, including 89 torture tests
that GCC exercises at multiple optimization levels. No explicit upstream
optimization level is replaced. The file also selects C++14 for a legacy
boolean increment test and opts 14 nested-function tests into an executable
stack for GCC trampolines. These choices are fixed before either linker runs.
Use `--opt 2` to retry an unoptimized case at the usual optimization level.

#### Refreshing the catalog

Run `uv run --script scripts/compiler-corpus.py index "$work"` with the
LLVM tools on PATH to regenerate the catalog offline. This reuses the
recorded exclusions and rejects changes in the discovered set. To update
a source revision, change [the pins](compiler_sources.py), review the per-case options, run
`scripts/compiler-corpus.py pack "$work"` with uv and review the resulting
manifest and archive. Keep the archive outside Git. The release-ready pair
uses the `sources-any` naming convention in `kevinheavey/bald-artifacts`.
Copy the reviewed manifest to `scripts/fixtures/compiler-corpus/sources.json`.
Run the [expanded survey](#expanded-compiler-suites) with all suites in plain
mode, then pass its `results.json` to `index "$work" --results PATH`.
Review any new reference exclusions, known differences and inventory counts
before accepting the update. The generator never automatically excludes a
Bald failure.

### Small compiler matrix

On x86-64 Linux, install GCC, G++, GNU ar and curl. Use the pinned Rust
toolchain for LLD. Run from the repo root with an executable work directory
outside the checkout. The runner builds and executes upstream code.

```sh
cargo build --release -p bald --no-default-features
work=/tmp/bald-compiler
uv run --script scripts/difftest-compiler-corpus.py "$work" --jobs 4
uv run --script scripts/difftest-compiler-corpus.py "$work" --list
uv run --script scripts/difftest-compiler-corpus.py "$work" --offline \
  --case 'gcc/eh/*' --mode archive-gc --mode incremental
```

Use `--bald PATH` for another build. Each selected suite downloads once into
`WORK/cache`. Every run verifies the pinned SHA-256 hashes in
[`fixtures/compiler-corpus`](fixtures/compiler-corpus) before compiling.
Copy that cache to another work directory for offline runs. No full GCC or
LLVM checkout, DejaGNU or CMake build is needed.

The [GCC cases](https://github.com/gcc-mirror/gcc/tree/3d8f71962fdc3a880594045bcdc213a78086f1e1/gcc/testsuite/g%2B%2B.dg/compat)
exercise ABI compatibility, exceptions and initialization across three
translation units. Each must exit zero with no output. The runner adapts
selected flags directly. It skips `gcc/abi/pr38736` without AVX and uses
`-O0` for `gcc/eh/new1` to preserve its allocation checks.
The [LLVM MultiSource programs](https://github.com/llvm/llvm-test-suite/tree/d2ab372c302d400d6eb6ba9b03f57861a4f82180/MultiSource)
are `city`, `compiler`, `frame_layout` and `hexxagon` (small input).
Both executables must match the upstream combined output and exit status.

The runner compiles each program once and passes the same objects to both
linkers. All six modes produce PIE executables.

| Mode | Operation |
|---|---|
| `plain` | Link the objects directly. |
| `gc` | Discard unused sections. |
| `archive-gc` | Archive all objects except the one defining main in reverse order, then link with section GC. |
| `partial-gc` | Each linker first combines the objects with `-r`, then links its own result with section GC. |
| `icf` | Enable safe identical code folding and section GC. |
| `incremental` | Change a constructor in an extra object from printing A to printing B. Check both versions with fresh LLD links and Bald's `--incremental` links at the same output path. |

The summary counts reported patch links separately. A correct fallback
still passes. Check `linkB.log` for the chosen strategy. OverlayFS can
prevent in-place reuse. For patch coverage use an executable tmpfs when
available.

Each invocation prints a fresh `WORK/run-*` directory. Its `results.json`
records tool versions, linker hashes, revisions and both verdicts.
`findings.tsv` lists cases where only the reference passed. Look in
`CASE/MODE/{reference,bald}/` for command logs, linker traces, binaries
and runtime output. Rerun one case with `--case llvm/city --mode gc`.
By default any reference or candidate failure fails the run. The shared
`--expect FILE`, `--update` and `--report-only` options are also available.
Keep run directories out of Git. Run the offline harness tests with
`uv run --script scripts/test-compiler-corpus.py`.

### Expanded compiler suites

Run `difftest-compiler-expanded.py` for breadth. The smaller runner above
remains the six-mode smoke test. Use a Bald build with the default LTO
feature. The GCC suites need gcc, g++, gcc-ar, GNU ld.bfd, GNU tar and
the pinned Rust toolchain. LLVM also needs Clang/Clang++, llvm-strip,
CMake, Ninja, make, lit and psutil. The following commands use uv to
supply the Python-distributed tools.

```sh
cargo build --release -p bald
work=/tmp/bald-expanded
# Run all five suites. Add --bald PATH to select another build.
uv run --with cmake==3.31.10 --with ninja==1.13.2 --with lit==23.1.7 \
  --with psutil==7.2.2 --script scripts/difftest-compiler-expanded.py "$work"
# GCC-only runs need no LLVM test-suite tooling.
uv run --script scripts/difftest-compiler-expanded.py "$work" --suite torture
uv run --script scripts/difftest-compiler-expanded.py "$work" --offline \
  --suite compat --suite lto --mode gc --jobs 4
uv run --script scripts/difftest-compiler-expanded.py "$work" --offline \
  --suite dg --case 'g++.dg/eh/*' --keep-passes
```

The first run fetches the selected upstream archives (about 163 MiB for
GCC and 344 MiB for LLVM). [The source pins](compiler_sources.py) include
SHA-256 hashes checked before extraction. `--offline` requires the archives
in `WORK/cache` and an installed toolchain. Each run extracts a fresh copy
and builds from source. Budget at least 12 GiB of scratch space for a full
run, especially for the LTO archive stress test. Keep `WORK` outside the
checkout.
Use an isolated development machine where you can run upstream programs.
Remove old `WORK/run-*` directories when you no longer need the evidence.

| `--suite` | Discovery | Cases on x86-64 Linux |
|---|---|---:|
| `torture` | GCC C torture execution programs, including IEEE and builtin tests with their support files | 1,840 |
| `dg` | C and C++ sources under gcc.dg and g++.dg with explicit `dg-do run` or `dg-do link` | 5,825 |
| `compat` | C and C++ compatibility programs grouped by `_main`, `_x` and `_y` | 108 |
| `lto` | GCC and G++ LTO entry points grouped with numbered companion files | 459 |
| `llvm` | SingleSource and MultiSource test definitions configured by CMake with Clang 18 | 2,093 |

These are discovered cases before reference qualification. LLVM included
1,484 ports of GCC torture tests on this host. Compiler versions, target
support, available libraries and timeouts affect the runnable subset.

The GCC adapter uses the source files as linker workloads. It handles
unconditional options, extra sources and simple C++20/23/26 requirements.
It takes the first LTO option set and uses a relocatable link for
assemble-only LTO cases. It does not interpret the full DejaGNU language,
complex target conditions, diagnostic checks,
optimization matrices or generated compatibility tests. GCC compiles the
objects once. GNU ld.bfd (or `BALD_REFERENCE_GNU_LD`) handles GCC
plugin LTO references and pinned LLD handles ordinary objects. Link tests
require an output file. Run tests use the same [execution checks](#gcc-execution-checks)
as the Rust harness. When output differs, the runner repeats the reference
to detect unstable output.

LLVM uses its own CMake targets and lit RUN and VERIFY commands. A Clang
launcher records each executable link with the pinned LLD. After the
reference lit run, the runner moves each passing program aside and replays
its driver command against the same objects with Bald. A second lit run
checks the new programs. Support tools stay linked with LLD.

Use `--list` to discover paths, then `--case 'GLOB'` to select programs.
LLVM paths start with `SingleSource/` or `MultiSource/` and omit `.test`.
`--mode plain` is the default. `--mode gc` adds section garbage collection
to final links. The default execution timeout is 30 seconds. For longer
LLVM benchmarks use `--suite llvm --timeout 240`. A test that times out
with the reference linker cannot establish a comparison.

Only reference passes are eligible for comparison. See `results.json`,
`findings.tsv` and `bald-passes.txt` in the printed run directory. Reference
failures remain visible. A suite with no eligible cases fails even with
`--report-only`. Use `--expect FILE --update` and then `--expect FILE` with
the same selection and mode to detect lost passes. A difference is a lead
to investigate, particularly for GNU ld versus LLD policy differences.

GCC keeps failing cases with per-stage logs, objects and NUL-separated
linker arguments. `--keep-passes` keeps successful GCC cases too. For LLVM
inspect `ninja.log`, `reference-lit.json`, `bald-lit.json` and the binaries,
`.link.json` records and `.bald.log` files in `build/`. Run offline harness
checks with `uv run --script scripts/test-compiler-expanded.py`.

## ELF version bytes

These checks require x86-64 Linux with glibc, GNU ld, and Clang. Run the
reference cases first, or supply a Bald build for the comparison:

```sh
cargo test --locked -p bald-test-support-python --test elf_version_bytes byte_version_references -- --ignored
BALD_TEST_LINKER=/path/to/bald \
  cargo test --locked -p bald-test-support-python --test elf_version_bytes byte_version_candidate -- --ignored
```

Set `BALD_TEST_VERSION_BYTES_DIR` to keep the generated inputs and outputs.
The version, version grammar, string, and build-ID repair checks compare
GNU/LLD reference links with fresh and retained Bald links. They write
`results.json` under the supplied directory.

```sh
BALD_TEST_LINKER=/path/to/bald \
BALD_TEST_VERSION_BUILD_SOURCE=COMMIT_OR_BUILD_LABEL \
BALD_TEST_VERSION_REPAIRS_DIR=/tmp/bald-version-repairs \
BALD_TEST_VERSION_KEEP_GOING=1 \
  cargo test --locked -p bald-test-support-python --test elf_version_bytes version_byte_repairs -- --ignored --nocapture
```

Set `BALD_TEST_VERSION_FAMILY` to `version`, `grammar`, `strings`, or
`build-id` to narrow the repair checks. `BALD_TEST_VERSION_REFERENCE_LLD`
selects a different LLD driver. The repair test stops after the first
difference by default. With `BALD_TEST_VERSION_KEEP_GOING=1` it records the
whole matrix and returns a failing status if any row differs.

## Native CTF differential tests

The Linux tests link GCC-generated CTF and graphs constructed through GNU
libctf, then check their types and bindings against the GNU oracle. They use
GNU binutils 2.44 and Python 3, with `BALD_REFERENCE_GNU_LD` and
`BALD_REFERENCE_LIBCTF` available for alternate installations.

```sh
BALD_TEST_CTF_WORK=/tmp/bald-ctf BALD_TEST_CTF_GRAPH_SEEDS=128 \
  cargo test --locked -p bald --test elf_debug_unwind native_ctf_ -- --nocapture
```

The Cargo test uses 16 graph seeds by default. Set
`BALD_TEST_CTF_GRAPH_START_SEED` to select the first seed and
`BALD_TEST_CTF_GRAPH_KEEP_GOING=1` to collect findings across the matrix.
Set `BALD_TEST_LINKER` to test an existing Bald binary.
`BALD_TEST_CTF_ORACLE_SELF_TEST=1` checks the compiler-generated oracle
against GNU links. The ignored `prepare_native_ctf_benchmark_inputs` test
generates the 20- and 100-object benchmark inputs under
`$BALD_TEST_CTF_WORK/bench`.

## Incremental fallback matrix

The matrix compares cached relinks with scratch links and records the result of
each edit, revert, repeat, and unchanged control. Use a new directory for
`BALD_TEST_FALLBACK_WORK`. It receives `metadata.json`, `results.json`,
`summary.txt`, and the case artifacts.

Set `BALD_TEST_FALLBACK_TARGETS` and `BALD_TEST_FALLBACK_SCENARIOS` to
comma-separated names to narrow the run. `BALD_TEST_FALLBACK_ROUNDS` repeats
the selected matrix. Set `BALD_TEST_FALLBACK_POLICY_BOUNDARIES=1` to run the
paired policy-limit cases, or `BALD_TEST_FALLBACK_REQUIRE_INCREMENTAL=1` to
require unchanged-image reuse and fail on full-link fallbacks.

The fixtures use Clang, LLVM ar and nm, Node, and Unicorn through managed
Python. Override tool paths with `CLANG`, `LLVM_AR`, `LLVM_NM`, and `NODE`.

## Fixed parameter audit

Dejasu finds fixed and correlated parameters across calls in the workspace.
Bald's root manifest lists supported libraries in
`workspace.metadata.dejasu.external-api` so Dejasu can account for downstream
callers. Install Dejasu from its checkout with `cargo install --path . --locked`,
then run it from the Bald workspace root. Use `--tests` to include test targets.
[Dejasu repository](https://github.com/kevinheavey/dejasu)

```sh
dejasu --json > fixed-parameters.json
```

## CLI audit

`bald-cli-audit` (crate `bald-test-support-cli-audit`) exercises GNU ELF
(both `ld` aliases and native Bald names), LLVM ELF, Mach-O, COFF, GNU/LLVM
MinGW and Wasm through the universal and standalone binaries, with direct
arguments and response files. Run it manually when auditing CLI changes; it
is not a required release gate. Build all five binaries first:

```sh
cargo build --locked --profile ci-test -p bald -p bald-elf -p bald-macho -p bald-pe -p bald-wasm
cargo run --locked --release -p bald-test-support-cli-audit -- target/ci-test --work /tmp/bald-cli-audit
```

Each driver's contracts run as separate tasks, each in its own directory
under the work directory, on `--jobs` threads (default: every CPU); the
operand sweep is split into slices of about 240 commands. Results merge in
the serial order, so reports from different job counts are identical apart
from timings and the task directory in paths. A full run takes about 18
seconds on four cores. It replaced `scripts/difftest-cli.py`, which took 72:
40 of those were linker time that only parallelism shortens, and the rest
was Python's process spawning and checks.

It generates flag-looking operands from the pinned LLVM arity tables and GNU
ld's help, including every position of multiargument options. Bald and Gold
extensions augment that inventory; driver and format selectors are tested
as literal operands too. Advisory compatibility options also get successful
link cases with flag-looking values. Wasm's separate operands are explicitly
enumerated. It checks warning-policy combinations
against the pinned reference linkers, observability controls against a plain
link, frontend and response-file equivalence, actual reuse on a repeated
incremental link with a named cache, and report destinations that alias
inputs or the main output. It tests paths containing spaces, quotes,
backslashes, Unicode and, on Unix, non-UTF-8 bytes. Failed commands
must not publish a new image; existing-output deletion follows the native
drivers' compatibility policy. Wasm preserves the existing output.
GNU MinGW output mode permutations also compare the DLL header bit and the
presence of automatic exports against the cross-linker.
Mach-O mode cases inspect the file type and dyld flag, and check that
conflicting PIE controls and options that require a different output kind
report an error and preserve existing output.
Relocatable Wasm cases compare the encoded memory limits and page size
against wasm-ld and check that invalid limits preserve existing output.
The sweep also rejects output switches for the wrong object format and
checks that streaming a binary image reserves standard output for its bytes.

The runner collects failures instead of stopping at the first one. Exit 0
means no findings; exit 1 means findings or an execution failure. Inspect
`summary.txt` and `findings.json` in the work directory, including captured
diagnostics, expanded commands, response-file mode, and binary hashes. A tool
or fixture failure also fails the run and preserves the partial report.
Use `--driver wasm` (repeatable) for a focused rerun. Clang and the pinned
Rust toolchain's LLD are required; GNU uses `BALD_REFERENCE_GNU_LD` or
`/opt/bald-test/binutils-2.44/bin/ld`, overridable with `--gnu-ld`.
GNU MinGW uses `BALD_REFERENCE_MINGW_LD` or the provisioned binutils 2.44
cross-linker, overridable with `--mingw-ld`.

Counts describe failed checks, not distinct bugs. Group reproductions by
cause before fixing them. `shared-control-symmetry` findings are design
review candidates: a control supported by the native drivers may be
intentionally absent elsewhere. Bald extensions are checked against Bald's
contract rather than a reference that rejects the extension. In particular,
Wasm's `--no-warnings` has its own oracle. There is no blanket failure
allowlist. Promote confirmed bugs into the normal regression suites as they
are fixed; the discovery runner itself can remain useful while findings are
open. Its oracle and mock-driver tests run with the workspace tests.

This is a deterministic contract sweep, not exhaustive option fuzzing or a
complete review of the public interface. Extend it by whole contract classes
(precedence, defaults, unsupported controls, transport, cached behavior), and
review the help/defaults inventory for asymmetries whose intended behavior
cannot be inferred from another linker. All work artifacts stay out of Git.

## Cloud validation

Keep this single line in the install settings for the prepared Debian trixie
snapshot. Use `scripts/setup.sh` for general Linux development on a fresh machine.

```sh
bash /workspace/bald/scripts/setup-cloud-bench.sh
```

Startup checks LLVM, the checkout's Rust toolchain, managed Python and the
CI-pinned nextest. It warms the same versioned LTO helper that tests use and
runs a small RELR regression. A failed check prints a warning and leaves the
machine accessible. The 100-second timeout has a five-second termination
grace period. **A successful startup alone does not certify validation.**

From `/workspace/bald`, run `bash scripts/setup-cloud-bench.sh --validate`
for the same steps with strict exit status and no startup timeout. Login
and interactive Bash sessions load a snapshot copy of the settings from
`/workspace/tooling/activate-bald.sh`. Source it manually in an existing
shell after setup. The cloud settings omit debug line tables in the
`ci-test` profile to save disk space.

### Extended tools and workspace tests

Run the following once when preparing a snapshot or updating dependencies.
Keep the larger downloads and full test suite outside the install command.

```sh
bash scripts/setup-cloud-bench.sh --extended
source /workspace/tooling/activate-bald.sh
scripts/test-all.sh --workspace-tests
```

The extended step adds AArch64 Linux, x64 MSVC and both x86 MinGW Rust targets. It
verifies Debian downloads against `scripts/cloud-validation.sha256`,
extracts them into a versioned directory under `/workspace/tooling` and
reuses that directory on later runs. Retain `validation-archives` there for
offline repairs if a mirror retires a package. LLVM 18 builds the native
helper and LLVM 22 supplies newer fixtures. The step also checks CMake,
Ninja, gold, musl, i386, ARM, AArch64, RISC-V, PPC64LE and MinGW. Linux i386 tests that
support `BALD_TEST_I386_RUNNER` use QEMU on this kernel. Wine runs Win64
programs. PE32 coverage here is compile and link only. Some tests require
the newer MinGW CRT from `scripts/build-mingw-crt.sh` or native i386 execution.
The snapshot includes Callgrind. Valgrind Memcheck needs matching glibc
debug symbols, which the base image lacks.

The workspace command runs nextest, doctests, the skip census and Linux
portability checks. For a focused check, append `-p PACKAGE`. Inspect the
skip census for tests that passed after reporting a missing dependency.
Use `uv run --managed-python --script scripts/test-skip-census.py --fail-on-skip`
after a focused run that requires every dependency.

## Skips in CI

A test or script that lacks what it needs prints `skipping: REASON`.
`scripts/check-skip-messages.py` refuses other wordings and early returns that
say nothing, because the census finds skips by that marker. A script that
checked nothing at all exits 77, and `scripts/test-all.sh` ends by naming those
stages.

`.github/skips/` holds one file per CI job that names the skips its host cannot
avoid, one regular expression per line with the reason above it. Another skip
fails the job: install the missing tool, or add a line that says why the host
cannot have it. macOS jobs only list their skips.

An `#[ignore]` test or a fuzzer runs only where something names it.
`scripts/check-test-runners.py` wants a row for each in
`scripts/expectations/test-runners.tsv`: the script or workflow that runs it,
or `manual:` and the reason.

## Compact cloud benchmark snapshot

Run `bash scripts/setup-cloud-bench.sh --bench` on demand, including after
source changes and before using cached measurements. This assumes retained
packages in `/workspace/tooling/apt/archives`, reference sources and fixtures
under `/workspace/reference`, and compact ripgrep captures in
`/workspace/bench-cloud`. Capture regeneration uses Rust 1.99.0.

The SHA-256 manifest in `scripts/cloud-bench.sha256` matches the signed
Debian trixie package index dated 2026-09-12. Restore missing or damaged
archives from the snapshot. The rolling mirror has dropped the pinned
Clang build. Each toolchain is probed separately and repaired only on failure.
Keep Cargo build directories in the checkout across snapshots. Linking
them to temporary storage forces a new release build after restoration.

The installer times tool checks, preparation and validation. It runs all
84 functional checks and 42 provenance traces, then writes
`/workspace/bench-cloud/readiness.json`. Run it on an idle machine with at
least four allowed CPUs, working strace and at least 20 GiB and 10% free
disk space. A full workspace test build can consume that reserve on the
32 GiB cloud disk. Check free space before benchmarking. Cargo checks all
three builds even if an old readiness report exists.

For a general cloud diagnostic, replace `--bench` with `--diagnostic`. It validates first, backs up any previous results.json and
summary.csv, then runs the snapshot's run.py. Use the relevant experiment
protocol under `scripts/results` for performance claims.

## Publishing a crate

```sh
cargo install cargo-semver-checks --version 0.51.0 --locked
uv run --script scripts/publish-crate.py bald-msvc-syntax
```

It first builds the library with the toolchain its `rust-version` names,
which must be installed, for example
`rustup toolchain install 1.88.0 --profile minimal`. The command takes one
workspace library crate and defaults to
`cargo publish --dry-run --locked`; append `--publish` to upload. A library's
first publication must be `1.0.0`; later versions are checked against the registry
baseline (default, all and no features; add `--target TRIPLE` for
platform-dependent APIs). Network failures and rate limits stop the release
rather than skipping checks. `--allow-dirty` forwards Cargo's option.
Binary-only packages need their own CLI/ABI checks.

To release the whole workspace, pass `--all` in place of a crate name:

```sh
uv run --script scripts/publish-crate.py --all
uv run --script scripts/publish-crate.py --all --publish
```

It takes every publishable crate in dependency order (normal, build, and
dev-dependencies that keep a version in the published manifest) and skips
versions already on crates.io, so it can be rerun after an interruption.
Keep each frontend's version on `main` in sync with its latest binary release
on GitHub and npm. The batch uses that version for the frontend's first
crates.io release, even if it is already past `1.0.0`. The `bald` name
reservation at `0.0.1` does not count as a binary release.
A dry run can only check crates whose
dependencies are already published, and reports how many wait. With
`--publish`, a crate that crates.io refuses for its rate limit waits, with
the crates that depend on it, while the rest go ahead. crates.io limits new
crates and new versions of existing ones separately, so version bumps keep
going up while new crates wait. The batch sleeps only when nothing else can
go, then retries. Any other failure stops the batch. `--limit N` stops after releasing N crates; a
rerun with a larger limit, or none, continues from there. Install the toolchain for every declared
`rust-version` first (1.85.0, 1.87.0, 1.88.0 and 1.97.0).

The rayon forks live outside the workspace, so publish them first, core
first, as the batch refuses to start without them:

```sh
cargo publish --locked --manifest-path third-party/rayon-core/Cargo.toml
cargo publish --locked --manifest-path third-party/rayon/Cargo.toml
```

## Relink fuzzing

`crates/bald-test-support-relink-program` generates a C program and edits to
it; `crates/bald-test-support-relink` applies seeded edits one at a time and
after each links through the relink cache into `live/` and with
`BALD_CACHE=0` into `scratch/`. Outputs must match byte for byte and the
program must run, except for some PE and Mach-O patches that match only in
behaviour.

A match in behaviour only counts when the program ran, or when something else
compared what the outputs mean; the summary counts the steps nothing ran as
`Unrun`. Without a PDB, PE images are compared only by running them, so where
Wine cannot run them every link writes one: its section contributions name the
parts of both images, and each relocated field, export, import, exception row,
symbol address and line must refer to the same part.

A linker that panics, dies of a signal, hangs or fails without an error is a
finding even when the scratch link fails the same way. So is a refusal by both,
unless its errors are about a function or variable that the edit defined twice.

The test suite runs a few short seeds per format. The environment turns that
into a long run:

| Variable | Meaning |
| --- | --- |
| `BALD_RELINK_FUZZ_STEPS` | Edits per seed; setting it selects the long mode (1000 seeds unless `BALD_RELINK_FUZZ_SEEDS` says otherwise). |
| `BALD_RELINK_FUZZ_SEEDS`, `BALD_RELINK_FUZZ_SEED` | How many seeds, and the first. A seed replays exactly. |
| `BALD_RELINK_FUZZ_SECONDS` | Start no new seed after this long. |
| `BALD_RELINK_FUZZ_JOBS` | Seeds run at once within each test. |
| `BALD_RELINK_FUZZ_SKIP` | Comma-separated edit kinds (`Revert`) and link flags (`--emit-relocs`) to leave out. |
| `BALD_RELINK_FUZZ_EMULATOR` | A Python with `unicorn`, to run Mach-O programs without a Mac. |
| `BALD_RELINK_FUZZ_KEEP` | Keep every session directory, not just failing ones. |
| `BALD_RELINK_FUZZ_TIMING` | Append one JSON line per step; `relink-fuzz-timing.py FILE...` groups them by verdict and lists steps where the cached link lost. |
| `BALD_RELINK_FUZZ_CHECKER` | Commands, separated as in `PATH`, that must accept the images each cached link leaves, by their exit status. Each finds the compiler command of the link in `BALD_RELINK_FUZZ_COMMAND`, one word per line. |
| `BALD_RELINK_FUZZ_MINIMIZE` | Shrink each failing seed's edits to the fewest that still fail the same way, replaying the session for each trial, and print them as a list for `scenario`. Takes minutes per failure. |

```bash
BALD_RELINK_FUZZ_STEPS=40 BALD_RELINK_FUZZ_SECONDS=1800 BALD_RELINK_FUZZ_JOBS=8 \
  cargo test --profile ci-test -p bald --test elf_relink_fuzz -- --nocapture
```

`--test elf_relink_fuzz_copies` relinks C++ programs whose objects share
inline functions, classes and variables, for x86-64, AArch64 and RISC-V. The
copies differ, so the program prints whose the link kept. It takes the
variables up to `SECONDS`, and `KEEP`; with `STEPS` it prints how many edits
were patched and why the others were not.

The Mach-O tests, in `crates/bald-test-support-relink-macho`, cover arm64 and
x86-64, plain C, C++ and units linked into a dylib. The C++ programs add
[exceptions, weak data, initializers, jump tables and tables of
pointers](../crates/bald-test-support-relink-cxx/src/lib.rs).
After a patch that moves code, instructions are compared only on arm64;
on x86-64 only running the program finds a wrong one.

A checker reads one image alone, so it also sees what both links get wrong
and what a comparison by behaviour or symbols leaves out. When one refuses
the relinked image, the report says whether it accepts the scratch link.
For Mach-O these are the proved checks of [images](../clanker-docs/macho-image-check.md)
and their [runtime tables](../clanker-docs/macho-runtime.md):

```bash
export LEAN_PATH=$(mktemp -d)
(cd verification && python3 ../scripts/compile-lean.py --deps \
  --exe MachoLinkImageMain --exe MachoLinkRuntimeMain MachoLinkImage)
uv venv /tmp/unicorn && uv pip install --python /tmp/unicorn/bin/python unicorn==2.1.4
BALD_RELINK_FUZZ_CHECKER=$LEAN_PATH/MachoLinkImageMain:$LEAN_PATH/MachoLinkRuntimeMain \
BALD_RELINK_FUZZ_EMULATOR=/tmp/unicorn/bin/python \
BALD_RELINK_FUZZ_STEPS=300 BALD_RELINK_FUZZ_SEEDS=20 BALD_RELINK_FUZZ_JOBS=4 \
  cargo test --profile ci-test -p bald --test macho_relink_fuzz relinks_match -- --nocapture --test-threads 1
```

`verification/macho_link_histories.py` runs a few fixed histories this way in CI,
without the emulator. Its `BALD_RELINK_FUZZ_SKIP` leaves out what makes most
links full.

For x86-64 ELF, [`check-relinked-elf.py`](check-relinked-elf.py) [compares each
image](../clanker-docs/system-link.md#comparing-other-linkers) with a plan of its current inputs.
It prints `not checked` for other machines, and for `-z start-stop-gc` with `--gc-sections`:

```bash
export BALD_LEAN_BIN=$(mktemp -d)
(cd verification && LEAN_PATH=$BALD_LEAN_BIN python3 ../scripts/compile-lean.py --deps \
  --exe LinkReferenceCompare LinkReferenceCompare)
BALD_RELINK_FUZZ_CHECKER=$PWD/scripts/check-relinked-elf.py BALD_RELINK_FUZZ_STEPS=40 \
BALD_RELINK_FUZZ_SECONDS=600 BALD_RELINK_FUZZ_JOBS=4 \
  cargo test --profile ci-test -p bald --test elf_relink_fuzz x86_64 -- --nocapture --test-threads 1
```

Timing samples are single unpaired `--no-fork` links of small programs: a
screen for losing routes, not a benchmark.

The [Lean checkers](../clanker-docs/link-pe-image.md) can judge every cached
output. A run spends most of its links on patches if it leaves out what makes
every link full:

```bash
export LEAN_PATH=$(mktemp -d)
(cd verification && python3 ../scripts/compile-lean.py --deps PeLinkImageRuntime --exe PeLinkRuntimeReplay)
BALD_RELINK_FUZZ_CHECKER=$LEAN_PATH/PeLinkRuntimeReplay BALD_RELINK_FUZZ_SKIP=Order,/opt:ref,--gc-sections \
  BALD_RELINK_FUZZ_STEPS=300 BALD_RELINK_FUZZ_SEEDS=20 \
  cargo test --profile ci-test -p bald --test pe_relink_fuzz -- --nocapture
```

That one only looks at the finished file. For PE, `BALD_RELINK_FUZZ_LEAN` names a directory with
`PeLinkMeaningReplay`, which [compares each program with its inputs](../clanker-docs/pe-link-meaning.md), also
when a patch leaves it different from a fresh link. It needs `llvm-cvtres` and does not check links with `/guard:cf`:

```bash
export BALD_RELINK_FUZZ_LEAN=$(mktemp -d)
(cd verification && LEAN_PATH=$BALD_RELINK_FUZZ_LEAN python3 ../scripts/compile-lean.py \
  --deps --opt 2 PeLinkMeaningCheck --exe PeLinkMeaningReplay)
BALD_RELINK_FUZZ_SKIP=Order,/opt:ref,--gc-sections,/guard:cf BALD_RELINK_FUZZ_STEPS=300 BALD_RELINK_FUZZ_SEEDS=20 \
  cargo test --profile ci-test -p bald --test pe_relink_fuzz -- --nocapture
```

Long histories find what short ones miss: of the bugs found so far, most
needed a hundred or more edits, as a patch's leftovers met a later edit
(a function moved out of an object that changes again, a member patched
in place and then rebuilt as it was). Hunt with a few hundred steps per
seed, `BALD_RELINK_FUZZ_STEPS=300`.

WebAssembly's tests, in `crates/bald-test-support-relink-wasm`, compile the
programs as C++ and link a static, shared, position-independent, threaded and
wasm64 module. The `roomy` and `units` variants always keep the room that a
re-placing patch needs, so they take those as well as in-place ones; the objects of `units`
are named as rustc's codegen units (`*.rcgu.o`). The `plain` and `rust`
variants are the same without COMDATs, weak symbols or constructors, which
make most edits link in full.
Re-placed modules are compared by what the program returns and exports rather
than byte for byte.

They can also hold every module against the Lean checkers: it must be valid
and, unless it is shared or position-independent, [mean what its inputs
say](../clanker-docs/wasm-link-meaning.md). CI runs a few edits
(`verification/wasm_link_histories.py`). For long histories, build the checkers and the linker,
then use the variables above:

```bash
export BALD_RELINK_FUZZ_LEAN=$(mktemp -d)
(cd verification && LEAN_PATH=$BALD_RELINK_FUZZ_LEAN python3 ../scripts/compile-lean.py \
  --deps WasmLinkMeaningProofs --exe WasmLinkMeaningReplay --exe WasmLinkValidMain)
cargo build --profile ci-test -p bald-wasm --no-default-features
BALD_TEST_LINKER=$PWD/target/ci-test/bald-wasm BALD_RELINK_FUZZ_STEPS=300 BALD_RELINK_FUZZ_SECONDS=1800 \
  cargo test --profile ci-test -p bald-test-support-relink-wasm --test checked -- --ignored --nocapture
```

`BALD_RELINK_FUZZ_VARIANT=units` runs only that variant. Node 24 is needed to
run wasm64 modules. Older versions only check them.

A failure keeps its session directory; `REPRO.txt` holds the seed, program,
edits with verdicts and fallback reasons, and the last commands. To inspect
the state before the failing step, rerun with `BALD_RELINK_FUZZ_STEPS` one
lower and `BALD_RELINK_FUZZ_KEEP=1`.

`coarse-time-mount.py SOURCE MOUNTPOINT` mounts a directory through FUSE
without root, rounding timestamps to whole seconds (`--tick 2` for FAT,
`--tick 0` for nanoseconds), to exercise the relink cache on coarse
filesystems; `--readdir-delay S` holds a forked link's teardown open. It exits
77 without FUSE.

### Real Git histories

[`replay-git-history.py`](replay-git-history.py) builds consecutive commits of an ELF project over each other
with the project's own build system. It links each output through the cache and from scratch and
compares the two, runs the project's test, and counts how often links were patched:

```sh
scripts/build-link-checkers.sh /tmp/checkers
scripts/replay-git-history.py ~/src/lua --bald target/release/bald --work /tmp/lua \
  --checker /tmp/checkers/LinkReferenceCompare --count 60 \
  --build 'make -s CC="gcc -B$TOOLS" CFLAGS="-O0 -g -std=c99 -DLUA_USE_LINUX" MYLIBS=-ldl lua' \
  --test 'cd testes && ../lua -e "_U=true" all.lua'
```

It also takes MinGW builds, whose programs `--test` can run with Wine. They are compared by `pe_facts.py`: header, imports,
exports, symbols, thread-local storage and constructor lists. The checker is then `PeLinkMeaningReplay`
([how to build it](../clanker-docs/pe-link-meaning.md#run-it)). Ubuntu's MinGW GCC ignores `-B` when it looks for a
linker, so `--setup` has to put a `collect2` that starts `$TOOLS/ld` or `$TOOLS/ld.lld` into `$TOOLS`.

Libtool and Automake delete the output before each link, so those links are never patches. Put an `rm` that
spares it first in `PATH` to test them. [What such runs found](../clanker-docs/elf-relink-histories.md#replayed-git-histories).

## Runtime differential fuzzing

`difftest-elf-runtime.py` generates small programs from a seed, links each
with GNU ld, the pinned LLD, and Bald as `ld.bfd` and as `ld.lld`, runs every
program (under qemu-user off x86-64) and compares what they print. It covers
x86-64, AArch64, Arm, PowerPC, ppc64 (GNU personality only: ELFv1), ppc64le,
RISC-V and s390x, skipping a target whose cross GCC, sysroot, qemu or `ld` is
missing (`scripts/provision-test-env.sh` installs them all). Programs come in
five families:

| Family | What the programs exercise |
| --- | --- |
| `thunks` | Branches between output sections placed around the target's branch range; the oracle is the same program with everything in `.text`. |
| `dynamic` | An executable and up to three shared libraries: interposition, copy relocations, versions, protected visibility, IFUNC, cross-module TLS, weak undefined symbols, pointer equality. |
| `tls` | TLS alignment up to 256 bytes, every TLS model and descriptors, three threads, IFUNC address equality, `ld -r` first. |
| `init` | Constructor and destructor order with priorities and legacy `.ctors`/`.dtors`, `.preinit_array`, and pointers into merged strings. |
| `relax` | RV64 and RV32 only, in assembly: calls, data, TLS and absolute addresses at the limits linker relaxation tests, and code alignment, linked directly, through `ld -r`, and by a script with `SUBALIGN`. |

`relax` programs check every value and alignment themselves and exit with the
number of the first failed check. If GNU ld's plain link of one works, Bald's
must too, whatever GNU ld makes of the seed's options: it can refuse its own
`-r` output. The bugs this family is for need a rare layout, so give it a few
hundred seeds (`--target riscv64,riscv32 --family relax --seeds 300`).

Each other family also varies static, static-pie, PIE and non-PIE executables, or
part of the program in a shared library. Bald as `ld.bfd` must print what GNU
ld's program prints. Bald as `ld.lld` may print what either reference's
program prints, or refuse a link LLD refuses: Bald's LLD personality follows
GNU ld on purpose in places, such as running `.ctors`. The summary counts
seeds where LLD and GNU ld disagree, and why seeds were skipped.

```bash
uv run --script scripts/difftest-elf-runtime.py /tmp/rt --seeds 200 --jobs 32
uv run --script scripts/difftest-elf-runtime.py /tmp/rt --target ppc --family thunks --seed 17 --seeds 1 --keep
```

A seed generates the same program on every host. A failure keeps
`WORK/TARGET/FAMILY/SEED` with the sources, `commands.sh` (every compile, link
and run) and `REPRO.txt`. To add a family, write a generator that returns a
`Program` (units with their compile flags, and modules: shared libraries, then
the executable) and register it in `FAMILIES`.

## Benchmarking against competitors

Profile the affected workload, then run
`bench-captured-apps.py --project NAME --runs 3` against a frozen Bald binary
with the same build configuration; reserve full corpora for qualification.
`scripts/update-benchmark-linkers.sh` checks out the Mold and Wild commits
pinned in the script (`setup.sh` uses the same pins).

Record the frequency policy on the actual test CPUs (governor, driver,
limits, shared policy CPUs; `bench_manifest.linux_host_controls` does this).

### Rust compiler link

This recipe builds Rust 1.100.0's optimized stage 1 compiler on x86-64 or
AArch64 Linux and captures the link that produces `librustc_driver.so` for
that host. Use
Python 3, Rustup, Clang, GNU binutils, `strace`, and `findmnt`. Supply
release builds of Bald and Mold. The recorded result used
the `bald-elf` binary from `scripts/build-release.sh -p bald-elf`.

`scripts/bench-rustc.py build` does the whole capture: it installs the
1.99.0 (bootstrap) and 1.100.0 toolchains with Rustup, downloads and checks
the 1.100.0 source and the CI LLVM build of the same LLVM revision
(`0a5579eb649d3634a9c30ac873300cc2944fa070`), writes `bootstrap.toml` with
the capture shims as the target linker (`prepare` alone writes only the
shims), and builds the stage 1 library. Clang and the Rust 1.100.0
`gcc-ld/ld.lld` are the defaults for the compilers and the linker the shim
runs (`--cc`, `--cxx`, `--reference`). It prints the capture's `link.json`.
A rerun reuses the downloads and the build tree.

```sh
work=/path/to/rustc-capture
scripts/bench-rustc.py build --work-dir "$work"
src="$work/rustc-1.100.0-src"
host=$(rustc +1.100.0 -vV | sed -n 's/^host: //p')
```

Keep the build tree and LLVM installation in place for replay. Select the
capture for the built driver if the build was repeated and there is more
than one `link.json`.

```sh
scripts/bench-rustc.py replay --capture "$work"/capture/link-*/link.json \
  --stage "$src/build/$host/stage1" \
  --llvm-lib-dir "$work/llvm/lib" --bald target/release/bald-elf \
  --mold /path/to/mold --output-dir "$work/results"
```

The runner verifies exports and compiles and runs a Rust program with each
replayed driver. It saves the input inventories, timing samples, and
validation receipts in `results.json` under the output directory.
[Reference results](../clanker-docs/BENCHMARKS.md#rust-compiler-elf).

`scripts/bench-scorecard.py` replays the same link as its `rustc-driver`
row. Save it once with Wild's `WILD_SAVE_BASE`, into the benchmark corpus
(`/home/user/reference/bench`, or `BALD_BENCH_ROOT`):

```sh
scripts/bench-rustc.py save --capture "$work"/capture/link-*/link.json \
  --wild /home/user/reference/wild/target/release/wild \
  --output-dir /home/user/reference/bench/rustc-driver
```

The saved tree (about 570 MiB) holds every input the link opens, for the
architecture it was captured on. The scorecard refuses a capture from
another CPU family, so each host family needs its own: run this recipe on
one host of the family, then copy the tree to the others.

### Application links

The scorecard's `zed-debug`, `bevy-dylib` and `mold-debug` rows replay three
links that `scripts/bench-apps.py` records from pinned revisions: Zed's
dev-profile executable, Bevy's `dynamic_linking` library, and Mold 2.42.1's
RelWithDebInfo executable built with Clang (the last C++ Mold, a mid-size
C++ debug link). `build` checks the app out and builds it (Cargo, or CMake
and Ninja for Mold) through an `ld.lld` shim that records the final link's
command and inputs, then prints that link record; `save` replays it with
Wild's `WILD_SAVE_BASE` into the benchmark corpus. Zed needs the system
packages its `script/linux` installs; Bevy needs ALSA, udev and Wayland
development packages; Mold needs zlib and zstd development packages. Each
build takes a few minutes on 32 CPUs.

```sh
reference=$(rustc +1.100.0 --print sysroot)/lib/rustlib/x86_64-unknown-linux-gnu/bin/gcc-ld/ld.lld
for app in zed-debug bevy-dylib mold-debug; do
  link=$(scripts/bench-apps.py build --app $app --work-dir "$work/$app" \
    --cc "$(command -v clang)" --cxx "$(command -v clang++)" \
    --reference "$reference" | tail -n 1)
  scripts/bench-apps.py save --app $app --link "$link" \
    --wild /home/user/reference/wild/target/release/wild \
    --output-dir /home/user/reference/bench/$app
done
```

The saved trees are about 6.5 GiB (Zed), 6 GiB (Bevy) and 1 GiB (Mold). The
scorecard runs `zed --help` (with `ZED_ALLOW_ROOT=true`) on Zed's output, so
the host needs Zed's runtime libraries; it loads Bevy's library with the
saved `libstd` and resolves the export `save` recorded; it runs
`mold --version` on Mold's output.

### Synthetic links

`scripts/bench-synth.py` generates C links shaped like large Rust links where
it matters to a linker (v0-mangled names of 100+ bytes, one section per
function, archives of which only part is needed, version scripts listing
thousands of exports), one shape per cost: `archive-scan` (member scan,
lazy table, member parse), `version-classify` (a dylib's export list),
`resolve-heavy`, `sections` (many small named sections) and `debug`
(write-heavy). `front-scan` (a twentieth of the archive members load) and
`front-load` (nearly all load, as in Zed) isolate the front end: tiny
function bodies and `--strip-all` leave little to lay out or write, so
Bald's write lead cannot hide a front-end loss. Each links in 15-45 ms,
so a change worth 1 ms on rustc-driver shows clearly. The `stage-*` shapes
each make one stage dominate: `stage-startup` (hundreds of near-empty
inputs), `stage-scan` (archives of which no member loads), `stage-select`
and `stage-select-wide` (every member loads; the same names in a quarter as
many members, to tell per-member from per-name costs), `stage-sections`
(few symbols, many sections), `stage-resolve` (objects only, many
distinct names) and `stage-gc` (every member loads for one function whose
siblings only call each other, so nearly every section and relocation is
garbage: per-section work done before or despite collection shows here). They are small at scale 1; run them across `--scales
1,4,16` to see a cost grow from cache-resident to real-link sizes, and judge
a change by the whole curve: one that wins small and loses large shows as a
crossover here rather than as a regression on a large real link.

`gen` compiles the shapes with Clang into `/root/scratch/synth/SHAPE` (scale
1) or `SHAPE-xN` (keep them out of Git). `run` compares Bald with Wild, or
with another Bald build (`--b-bald`), in paired fresh-output runs timed to
the original process's exit. Against Wild it also runs Wild pinned to the
CPUs of the host's largest last-level-cache domain (`--wild-cpus`, `auto` by
default, `none` to skip): Bald restricts itself to that domain on hosts with
several, so the pinned run compares the linkers on equal hardware.
`--phases` adds each linker's phase medians, grouped into front end, layout
and write, from separate runs: Wild's `--time` reads the clock often, which
is slow on hosts using the HPET clock source, so take totals from the plain
runs.

```sh
scripts/bench-synth.py gen --shapes stage-select,stage-resolve --scales 1,4,16
scripts/bench-synth.py run --shapes stage-select,stage-resolve --scales 1,4,16
scripts/bench-synth.py run --phases
scripts/bench-synth.py run --shapes archive-scan --bald base/bald --b-bald target/release/bald
```

### Ladder links

`scripts/bench-ladder.py` times Bald against Wild (pinned to the largest
cache domain) on the simplest links that differ by one thing each: one
object; N objects of one empty function; the same in archives; cross-member
calls; long Rust-like names; eight functions per member, one section each;
as many unreferenced members again; rustc's flags (`--gc-sections`,
`--build-id`, `-z relro -z now`, `--strip-all`); then members whose other
functions are garbage, with unwind info, and calling each other.
`--functions` sets the functions per member from the sections rung on. Inputs are assembled from
generated assembly, and large links pass a response file. Where Bald's ratio
to Wild drops between two rungs, the rung's addition is the cost to find;
run several sizes, since some costs appear only once a link outgrows the
cache.

```sh
scripts/bench-ladder.py run --sizes 1000,4000,16000
scripts/bench-ladder.py run --rungs unused,flags --sizes 16000,64000 --pairs 15
scripts/bench-ladder.py run --rungs flags,dead,unwind,deadcalls --sizes 4000 --functions 64
```

### Whole-build links

`scripts/bench-build.py` replays all 497 links of Firedancer's `make all`
(Clang, -g; mostly unit and fuzz tests sharing library objects) the way the
build runs them: each round is a clean build, J links at a time on the
first J CPUs, each link writing `$@.tmp` that is then renamed, with every
linker's defaults (Bald's relink cache on). It reports the time until the
last link returns, the time until every process the links left has exited,
and the round's cgroup CPU time, as paired ratios against the first
`--linker`; `--edits` adds an edit-relink loop on three outputs. This is
where per-link fixed costs, contention between concurrent links and the
default cache's work show; the single-link harnesses run cold with the
cache off. It needs root (a cgroup per round) and a Clang toolchain, and
the links still read the host's crt files, libc and libgcc, whose hashes
the save records.

```sh
scripts/bench-build.py build --work-dir "$work/firedancer" \
  --cc "$(command -v clang)" --cxx "$(command -v clang++)"
scripts/bench-build.py save --work-dir "$work/firedancer" \
  --output-dir /home/user/reference/bench/firedancer
scripts/bench-build.py edits --source "$work/firedancer/source" \
  --capture-dir "$work/firedancer/source"
scripts/bench-build.py run --linker bald=target/release/bald \
  --linker mold=/home/user/reference/mold/target/release/mold --edits
```

The build needs the packages Firedancer's `./deps.sh check` names and Mold
on PATH (its Makefile then selects `-fuse-ld=mold`; the shim keeps the
recorded arguments). The saved corpus is 178 MiB.

`edits` makes the edit loop real: for each of the three outputs it compiles
five versions of one library source (a new log line, a reworded string, a
same-size constant change, a new helper function, the original again) with
the build's exact command into the corpus's `edits/`, and checks that the
original compiles back to the corpus's object byte for byte. `--source` is a
checkout of the pinned revision; `--capture-dir` is the directory the
corpus's build ran in (its objects' debug paths name it), so a checkout
elsewhere compiles with a `-ffile-prefix-map` to it. A published corpus has
no `edits/`: its edit loop then flips one byte of the first own object's
string data, which mostly changes merged sections real edits leave alone.

### Commit series relinks (Linux and macOS)

`scripts/bench-incremental-series.py` replays a pinned commit series
(`scripts/incremental_series.py`, entries with `'script': 'cargo'` or
`'cmake'`) through the project's own build, one first-parent commit per
step: `ruff-2026-12`, `rust-analyzer-2026-12`, `typst-2026-12` and
`cmake-2026-12`. The script is Clang's `--ld-path`. Each step compiles
once, and the measured link runs once per arm on the same inputs, in
rotated order. The arms are
Bald with its defaults, Bald with `--no-incremental --cache=0`, the
`baseline-*` twins with `--baseline`, and the rivals found: Mold and Wild
on Linux, Apple `ld` and `ld64.lld` on macOS. Use `--rival NAME=PATH` to
add or replace a rival, or `NAME=` to drop one. Each Bald arm's outcome
(patch, re-place or full, with Bald's reasons) comes from `--stats`. After
each step, every arm's binary runs the series' check command, and the run
fails if their outputs differ.

In a Cargo series each arm's output goes where Cargo puts the binary, under
a target directory of the arm's own, and has Cargo's life: deleted before
each link, hard-linked to `target/<profile>/` after it, and at a new path
when a dependency's version changes the unit's hash. An arm starts there
with no output and no cache. The summary counts those links and the ones
that follow them, and gives what each arm's outputs and the caches beside
them take on disk at the end. `--fixed-output` links every step to one
path, over the previous output, as every run before 2026-12-23 did: do not
compare times between the two. CMake keeps its outputs, so its series
always runs that way.

```sh
scripts/bench-incremental-series.py --series ruff-2026-12 --directory "$work/ruff-series" \
  --bald target/release/bald --rival mold=/home/user/reference/mold/target/release/mold \
  --rival wild=/home/user/reference/wild/target/release/wild
# Two Bald commits, paired on the same inputs:
scripts/bench-incremental-series.py --series ruff-2026-12 --directory "$work/ruff-series" \
  --bald target/release/bald --baseline "$control/bald" --no-rivals
```

Series entries with `'script': 'cmake'` configure a Ninja build with Clang
once and build the series' target at each step (`cmake-2026-12` builds
CMake itself). Checks run each arm's binary from the build's own output
path; a check's `stdin` or argument after `@` names a file under
`scripts/` (`series-checks/` holds the typst and CMake check inputs).
`--summarize REPORT` prints an earlier run's summary again.

A ruff step takes about 10 s on a 32-thread host. The report (`report.json`
in the directory) keeps every link's time, outcome and `--stats` lines.

## Crate-size build experiments

`scripts/crate-merge/` measures how the crate line limit affects build
times by merging crates into modules of other crates in throwaway
worktrees. Results are in `clanker-docs/crate-size-builds.md`.

```bash
work=/path/to/scratch
git worktree add --detach "$work/base" HEAD
git worktree add --detach "$work/absorb-5000" HEAD
scripts/crate-merge/merge_crates.py plan --repo . --limit 5000 --mode absorb-only --out "$work/plan.json"
scripts/crate-merge/merge_crates.py apply --repo "$work/absorb-5000" --plan "$work/plan.json"
scripts/crate-merge/fixups.sh "$work/absorb-5000"
(cd "$work/absorb-5000" && cargo check --workspace --all-targets --offline)
scripts/crate-merge/time_builds.py clean --root "$work" --trees base,absorb-5000 --rounds 3 --out "$work/clean.tsv"
scripts/crate-merge/time_builds.py incr --root "$work" --trees base,absorb-5000 --reps 3 --out "$work/incr.tsv"
```

`absorb-only` folds a crate into its only dependent while the result
stays under the limit; `greedy` also folds crates with several
dependents. Crates the tool cannot move mechanically (features, build
scripts, binaries, `CARGO_*` reads, path reads, `$m:ident` macro
arguments) stay put; `plan` lists them with reasons. Merged trees
compile, but tests that open fixtures by path are not fixed. Each tree's
target directory takes about 30 GB; `time_builds.py` keeps one at a time
and stops a build when free disk falls under `--min-free` GB. With no
limit, `cargo test --no-run` of a crate that absorbed hundreds of others
builds hundreds of test binaries (150 GB once); set `NOTEST=<tree>` for
`incr` to skip those test builds.

## Native Windows bootstrap

Start from x64 Windows Server 2025 (Server Core is enough). The repository is
private, so transfer a Git bundle (`git bundle create bald-main.bundle main`)
instead of typing a GitHub token on the server. Enable the inbox OpenSSH
server, copy `setup-windows.ps1` and the bundle over, and in an elevated
PowerShell session run:

```powershell
Set-ExecutionPolicy -Scope Process Bypass -Force
& "$HOME\setup-windows.ps1" `
    -RepositoryUrl "$HOME\bald-main.bundle" `
    -SshPublicKey 'ssh-ed25519 AAAA... workstation'
```

Setup is idempotent. A bundle clone has the bundle as `origin`; repoint it
before pushing. The clean pre-edit build is kept as `BALD_BASELINE` and
`origin/main` as `BALD_MAIN`, which `bench-pe.ps1` compares a rebuilt
candidate against. Setup grants the large-page privilege, effective after
signing out and back in. Chromium and the application suite need extra
components; see [windows-perf.md](windows-perf.md).

`setup-windows.ps1` has no help text, so its non-obvious options are:

- `-SshPublicKey KEY` disables SSH password authentication; `-SkipSsh` leaves
  remote access alone.
- `-BenchmarkRoot D:\bald-bench` names a formatted data disk; otherwise a
  volume labelled `BALD_BENCH` or `DATA` is used, never a guessed disk.
  `-InitializeAzureNvme` stripes and formats only unused Azure `NVMe Direct
  Disk` devices.
- `-ExcludeBenchmarkFromDefender` is for disposable VMs only.
- `-SkipLargePagePrivilege`, `-ResetBaseline` (replace `BALD_BASELINE`/
  `BALD_MAIN`), and `-SkipLtoSdk`, `-SkipTestLlvm`, `-SkipMsys2` (tests needing
  them then fail or skip).

In each later PowerShell session, load the LLVM and MSVC environment:

```powershell
cd C:\src\bald
. .\scripts\windows-env.ps1
```

### Packages from vcpkg

[`vcpkg-corpus`](vcpkg-corpus/README.md) builds Windows packages with `link.exe` and with Bald, and compares them.

## Prebuilt artifacts

Preparing a host compiles workloads and toolchains for hours, but their
results do not depend on the host. `scripts/artifacts.py` fetches them from
the public releases of
[bald-artifacts](https://github.com/kevinheavey/bald-artifacts) without
credentials; `scripts/artifacts.json` pins each by SHA-256. You rarely call
it directly: `setup-windows.ps1` fetches the test LLVM and PE LTO SDK, and
`prepare-windows-apps.py`, `prepare-windows-llvm.py`,
`prepare-windows-blender.py` and `prepare-windows-o3de.py` fetch each
capture, before building them. A
toolchain is fetched only for its build script's exact contents and LLVM
version (`artifacts.py key`), a capture only for its exact preparation recipe;
otherwise, or with `-NoFetch`/`--no-fetch`, they build as before. Fetching all
seven application captures takes about a minute instead of hours.

```powershell
uv run --script scripts/artifacts.py fetch godot --platform windows-x64
```

The Chromium `chrome.dll` capture (2.7 GB) replaces a Chromium checkout and
build for `bench-chromium-windows.py`. Its restore holds the captured command
line and revision where `--evidence` expects them:

```powershell
uv run --script scripts/artifacts.py fetch chromium --root D:\chromium-restore\src
uv run --script scripts/bench-chromium-windows.py --build D:\chromium-restore\src\out\BaldPerf `
    --evidence D:\chromium-restore\src\bald-chromium --include-lld
```

A release holds one kind and platform (`captures-windows-x64`,
`captures-macos-arm64`, `captures-linux-x64`, `tools-windows-x64`,
`tools-linux-x64`, `sources-any`). Each artifact
is a manifest plus `.tar.zst` parts below GitHub's 2 GiB asset limit. A
capture's archive holds exactly the inputs it records under the workload root
(`D:\bald-workloads` by default), its fixtures and runtime files, and the
license notices of its object code. Inputs outside the root are host
toolchain files: vendor SDKs and runtimes (Microsoft's licenses forbid
redistributing them) and the pinned LLVM. Fetching requires each by SHA-256
before downloading, and restores the capture's copies of vendor libraries from
the host's originals. `--root` restores elsewhere: paths are rewritten, and
the debugger probe sets breakpoints at the compile-time paths. Identical
inputs are packed once and copied when fetched. Objects compiled with `/Zi`
(O3DE) name their compiler PDBs by absolute path; the capture also keeps a copy
beside each archive, where LLD, `link.exe` and Bald look next, but RAD reads
only the named path. Restore such a capture at its original root
(`D:\bald-workloads`) to benchmark RAD with its debug types.

To publish, prepare a workload as usual, then pack it with its notices and
upload it with `gh` logged in; commit the updated `artifacts.json`:

```powershell
uv run --script scripts/artifacts.py pack-windows-app lld --out D:\artifacts `
    --license D:\bald-workloads\llvm-project\llvm\LICENSE.TXT `
    --license D:\bald-workloads\llvm-project\lld\LICENSE.TXT
uv run --script scripts/artifacts.py publish D:\artifacts\lld-<key>.json
```

`--cargo-lock` adds the notices of every crate a Rust workload compiled;
`pack-tree --key "$(artifacts.py key SCRIPT --extra VERSION)"` packs a
toolchain installation. Object code under GPL, LGPL or MPL terms also needs
its corresponding source published beside it: the Blender capture links
FFmpeg, GMP, FFTW, FLAC, x264, libsndfile, OpenAL and others, so `sources-any`
holds Blender's pinned source and each such dependency's upstream archive,
verified against Blender's own `versions.cmake` hashes, with a `SOURCES.md`.
Likewise `sources-any`'s `chromium-775573f2` holds the Chromium capture's
FFmpeg, Blink, ISimpleDOM and Symphonia sources at the captured revision.
`pack-chromium` packs the captured `chrome.dll` link and what its probes run;
Chromium links FFmpeg, WebKit-derived Blink code and other LGPL/MPL code, so
it is published only with those sources.

### Mach-O captures

`captures-macos-arm64` holds the 16 arm64 links behind the
[Mach-O benchmarks](../clanker-docs/BENCHMARKS.md#mach-o), captured on an
Apple M4 with Xcode's SDK 26.1: `clang-21`, `clang-tblgen`, `llvm-tblgen`,
`libLLVM.dylib`, `lld` and `opt` (LLVM 21.1.0), `ra-debug` and `ra-release`
(rust-analyzer `3332931`), `rg-debug` and `rg-release` (ripgrep 15.2.0),
`swift-format` (602.0.0), `ruff-debug` and `ruff-release` (0.16.9),
`typst-debug` and `typst-release` (0.14.2), and `bald-1.0.0-debug`. Each
one is a link captured by `scripts/capture-macho-link.py`, a wrapper around
Apple `ld` that the build used as its linker: `NAME/links/exe.args` holds
the arguments, one per line and without `-o`, and `NAME/inputs/` the object
files and archives the build made. Fetching rewrites the arguments to the new
location, so a link replays directly. All 16 are 1.5 GiB to download and
8.3 GiB unpacked:

```sh
uv run --script scripts/artifacts.py fetch clang-21 --root ~/bald-bench/cap
target/release/bald $(cat ~/bald-bench/cap/clang-21/links/exe.args) -o /tmp/clang-21
```

`scripts/bench-macho-captures.py` runs the scorecard: it fetches whichever
rows are missing, links each with Bald, Apple `ld` and `ld64.lld`, checks
that every output gives the same answer to a small input (compiling a C
function, formatting Python or Swift, rendering a Typst page, searching
text), times rotated rounds, and prints the table with bootstrap intervals
and the geometric means the README quotes. `--rounds 0` only links and checks;
naming cases (`clang-tblgen`, `llvm-tblgen` and `bald-1.0.0-debug` are not
table rows) runs just those.

The root defaults to `~/bald-workloads`. Inputs read from Xcode, the SDK,
rustup (Rust 1.99.0 or 1.100.0) and Homebrew (`libzstd.dylib`, for
the LLVM links) are not published. Fetching requires them by SHA-256, and the
SDK by its `SDKSettings.json`, because `-lSystem` and the other libraries
come from it. After an Xcode update `--allow-host-differences` fetches anyway
and lists what differs: the link still replays, but against other SDK files.
Search paths into the original build tree become empty directories, since no
library was found in them.

To capture a build, point its linker at the wrapper and set `CAPTURE_DIR`,
for example `RUSTFLAGS="-C link-arg=-fuse-ld=$PWD/scripts/capture-macho-link.py"`
for Cargo or `-Xswiftc -ld-path=...` for SwiftPM. To publish the capture, pack
its directory with its notices:

```sh
uv run --script scripts/artifacts.py pack-macho-capture ruff-debug CAPTURE_DIR --out /tmp/artifacts \
    --license RUFF_CHECKOUT/LICENSE --cargo-lock RUFF_CHECKOUT/Cargo.lock
uv run --script scripts/artifacts.py publish /tmp/artifacts/ruff-debug-<key>.json
```

The rust-analyzer, Ruff and Typst links contain MPL-2.0 crates
(`option-ext`, `colored`, `version-ranges`). `sources-any`'s `crates-mpl`
holds their crates.io source archives.

### SDK-free Mach-O workloads

`captures-macos-arm64` also holds seven workload directories for
`scripts/bench-linux-cross.py`, so Mach-O links of real programs run on Linux:
`objc-macho-arm64`, `objc_cat-macho-arm64`, `swift-macho-arm64`,
`cpp_thread-macho-arm64`, `openssl-macho-arm64` (Homebrew's `libcrypto.a`),
`sqlite-macho-arm64` and `zstd-macho-arm64`, the programs of
`scripts/real-macho.py` built for macOS 11 with Xcode 26.1's drivers. Linux
cannot build them, as it has no Apple SDK. `scripts/capture-macos-cross.py
WORK` builds and captures them on a Mac; `scripts/prepare-linux-cross.py
WORK --only NAME...` fetches them on Linux (all seven, 4.4 MiB, by default).

No SDK file is published. Each `.tbd` the link loads is replaced by a stub at
the same path under the workload's `-syslibroot` that keeps the library's
install names, versions and re-exports and exports only what the program
imports. The only toolchain files kept are `libclang_rt.osx.a` (LLVM) and
Swift's `libswiftCompatibility*.a`, with their licenses in `NAME/licenses/`.
Before packing, the script re-links each workload with `ld64.lld` and Apple
`ld` under `sandbox-exec`, which blocks reads outside the workload, and with
`--bald` checks Bald's output against the exports and imports recorded from
Apple `ld`'s real link. `workload.json` also records the real program's exit
code and output for a later Mac-side run of Bald's output. To publish new
captures:

```sh
scripts/capture-macos-cross.py /tmp/bald-macos-cross --bald target/release/bald --pack /tmp/artifacts
uv run --script scripts/artifacts.py publish /tmp/artifacts/sqlite-macho-arm64-<key>.json
```

### Linux captures

`captures-linux-x64` holds the expensive rows of the canonical scorecard and the
whole-build replay, captured on the devbox (Ubuntu 24.04): `rustc-driver`
([Rust compiler link](#rust-compiler-link)), `zed-debug`, `bevy-dylib` and
`mold-debug` ([Application links](#application-links)), each a Wild
`WILD_SAVE_BASE` tree with its `run-with` script, and `firedancer`
([Whole-build links](#whole-build-links)). `bench-scorecard.py` and
`bench-build.py run` fetch whichever is missing from `BALD_BENCH_ROOT`
(default `/home/user/reference/bench`), so a new host needs no Rust compiler,
Zed, Bevy, Mold or Firedancer build. By hand:

```sh
uv run --script scripts/artifacts.py fetch zed-debug --allow-host-differences
```

The trees publish the build's own objects and archives. The distribution's
files (glibc, libgcc, libstdc++, and the system libraries Zed and Bevy link,
whether mirrored under `usr/` or copied into a capture's `inputs/`) are
required by SHA-256 and copied from the host, so their packages need to be
installed. Wild's rewritten `libc.so` and `libm.so` scripts are published.
After a distribution update, `--allow-host-differences` (which the benchmark
scripts pass) lists the differing files and uses the host's, as a fresh
capture there would. Rust captures carry the license files of every crate
their objects' debug information names (`--crates-from-objects`); Zed is
GPL-3.0-or-later, so `sources-any`'s `zed-f6b2faf8` holds its source at the
captured revision and every dependency's (`cargo vendor`).

To publish a capture, pack its directory with its notices:

```sh
uv run --script scripts/artifacts.py pack-linux-capture bevy-dylib /home/user/reference/bench/bevy-dylib \
    --out /tmp/artifacts --license BEVY/LICENSE-MIT --license BEVY/LICENSE-APACHE --crates-from-objects
uv run --script scripts/artifacts.py publish /tmp/artifacts/bevy-dylib-<key>.json
```

`tools-linux-x64` holds the GNU ld 2.44 builds `build-gnu-ld.sh` installs
under `/opt/bald-test` (native with libctf, MinGW, and the multi-target cross
ld), about nine CPU-minutes of compiling. The script fetches a build of its
exact contents for that prefix (`artifacts.py key build-gnu-ld.sh --extra
PREFIX`) before compiling; GNU ld embeds its prefix, so another prefix,
`BALD_NO_FETCH=1` or a host without uv builds as before. `sources-any`'s `binutils-2.44` holds the upstream release
and the build script.

### LLVM MultiSource

`bench-llvm-multisource.py` uses LLVM's `llvm-test-suite` at
`llvmorg-23.1.1`. Prepare once with CMake 3.21 or later, Ninja and native
Clang. LLD captures each final executable link, including its startup objects
and resolved libraries. Replay uses the captured arguments and compiled
objects directly. It runs the upstream lit recipes and output checks with both
linkers.

Fetch the corpus from the
[`captures-linux-x64` release](https://github.com/kevinheavey/bald-artifacts/releases/tag/captures-linux-x64).
The Linux x86-64 bundle contains SQLite, MiniSat, and TSVC. It includes
compiled workload objects, runtime fixtures and upstream notices. Replay
checks the host toolchain inputs against the recorded hashes. This capture
uses Debian 13.6 with glibc `2.41-12+deb13u4` and GCC runtime and development
libraries `14.2.0-19`.

```sh
uv run --script scripts/artifacts.py fetch llvm-multisource --platform linux-x64 \
    --root /tmp/llvm-multisource

uv run --with lit --with psutil --script scripts/bench-llvm-multisource.py run \
    --corpus /tmp/llvm-multisource --work /tmp/multisource-result \
    --bald target/release/bald --runs 3
```

Add `--from /path/to/manifest.json` to `artifacts.py fetch` to unpack a
local bundle. Keep its `.tar.zst` alongside the manifest.

Omit `--runs` for runtime validation alone. Timing uses paired, order-balanced
direct links with fresh outputs, Bald's cache disabled and matched thread
limits (`--threads`, default 1). The report retains every selected workload,
both lit outcomes and raw link timing samples. Three rounds are a diagnostic.
Pass repeatable `--test` target paths or quoted globs to narrow a run.
`--reference` selects an alternate LLD binary.

To capture the full configured suite or use a different host toolchain:

```sh
git clone --depth 1 --branch llvmorg-23.1.1 \
    https://github.com/llvm/llvm-test-suite.git /tmp/llvm-test-suite
uv run --script scripts/bench-llvm-multisource.py prepare \
    --source /tmp/llvm-test-suite --build /tmp/multisource-build \
    --corpus /tmp/multisource-local
```

Use `--test 'MultiSource/Applications/*'` to prepare a subset, or
`--release-set` to prepare the published selection and its license notices.
For publication, pack that selection with `artifacts.py pack-tree` using
`--kind captures --platform linux-x64` and the first 16 hex digits of
`sha256sum CORPUS/corpus.json` as the key. Then use `artifacts.py publish` to
upload it and pin its manifest.

## WebAssembly

[The backend guide](../crates/bald-wasm/README.md) describes scope, and
[WASM-BENCHMARKS.md](WASM-BENCHMARKS.md) the benchmark procedure.

## Rollup verification

This workflow applies only to cloud swarms that assign topic and main
publishers. Those roles last for the run. For ordinary changes, follow
[the standard checks](../AGENTS.md) and the user's merge instructions.
A branch under `codex/ready/` alone does not queue a merge.

The topic publisher pins a recent main commit and the worker tips, merges them
in a stable worktree and runs the expensive tests there. Give each topic its
own persistent Cargo target and Lean build directories. Keep logs and caches
outside Git. A long build on one topic must leave other topics free to publish.

Stage the combined tree including conflict resolutions. Run
`scripts/check-integration-tree.sh` before verification. For a batch of
checked branches, run `scripts/check-before-commit.sh --quick`, focused
tests and affected Lean verification. Recheck changed or uncertain inputs.
Use the [standard checks](../AGENTS.md) for new work. Before committing,
pass the printed tree ID to the same script to confirm the tree stayed fixed. Record these fields
in the topic merge commit body, replacing the placeholders.

```text
Validated-main: <full main commit ID included in the candidate>
Validated-checks: <commands that passed and their exact targets>
Validated-inputs: <tool versions, flags, dependencies, generated inputs and platform>
Validation-gaps: <skips, missing tools, untested modes or none>
```

The commit identifies the tested tree. For an existing published batch, send
the evidence with the exact commit and tree IDs. Do not rewrite its history.

### Worker reports and publisher intake

Workers use the same four fields. Pin main when starting the worktree. Stage
all changes and save the candidate tree **before** checking it. For example,
for a change to this reporting tool based on the fetched main tip, run from
the repository root with an isolated Cargo target directory.

```sh
set -e
main=$(git rev-parse --verify 'origin/main^{commit}')
candidate=$(scripts/check-integration-tree.sh)
tree=${candidate#Candidate tree }
scripts/check-before-commit.sh
python3 scripts/test_worker_evidence.py
python3 scripts/test_integration_tree.py
body=$(scripts/worker-evidence.py body --main "$main" --tested-tree "$tree" \
  --checks 'scripts/check-before-commit.sh, python3 scripts/test_worker_evidence.py, python3 scripts/test_integration_tree.py' \
  --inputs "$(uname -sm), $(git --version), $(python3 -V) stdlib, $(rustc -V), $(cargo -V), release Clippy --workspace --all-targets --locked, Cargo.lock" \
  --gaps none)
git commit -m 'Collect worker verification reports from Git' -m "$body"
scripts/worker-evidence.py read HEAD
```

Supply actual passing commands and exact targets, modes, dependencies and
generated inputs. Replace `none` with any gaps. Use one nonempty line per
value. The generator uses `check-integration-tree.sh`, rejects unstaged or
untracked inputs and adds `Tested-tree` with the full staged tree ID.
Passing the saved ID with `--tested-tree` catches changes during testing.
Repeat verification after a rebase or conflict resolution.

Publishers fetch the worker refs and read one or more tips in one invocation.
For example, to inspect a worker alongside the pinned topic at HEAD, run

```sh
git fetch origin refs/heads/codex/ready/lean/Report28
scripts/worker-evidence.py read FETCH_HEAD HEAD
```

Use the returned full `commit` IDs for integration and check the corresponding
`tree` IDs. The JSON array follows argument order. Each entry has `ref` and
`issues`. Resolved reports include `commit`, `tree` and `fields` mapping exact
body labels to lists. Older topic reports may repeat checks or continue
text fields up to the next label or blank line.
A missing `Tested-tree` is allowed. When present it must match the commit tree.
`Validated-main` must be a full ancestor commit ID. Compare it with the intended
main pin and review any intervening changes. Fetch missing history if needed.

Exit 1 flags any unresolved ref, missing or empty required field, duplicate
ID or inconsistent evidence while retaining the other reports. Exit 0 only
describes report structure. Review all claims and gaps against AGENTS.md
and the actual inputs. Never execute field values or use metadata to waive
a check. The tool cannot establish that a reported command ran or passed.

### Main merge checks

The sole main publisher takes the first checked batch, giving verification
speedups priority. Keep the full worker and topic gates above. Check their
results against the pinned commits. Missing required checks and known
relevant failures block publication. Apply the worker rules to new work.

1. Stage the merge. Run `scripts/check-integration-tree.sh TESTED_COMMIT`
   against the tested topic. Exit 0 means identical Git trees. Exit 1 lists
   differences including both sides of renames. Resolve comparison errors
   (exit 2) before proceeding.
2. Always run `scripts/check-before-commit.sh --quick`. Run focused tests for
   conflict resolutions and new interactions with main. Verify newly affected
   Lean modules and their affected dependents, including changes to the Rust
   behavior they model, generated definitions, proof imports or build settings.
   For example, recheck a reader proof when main changes the parser it uses.
3. Reuse passing results for unchanged inputs. For previously checked work,
   defer broad Aeneas reruns and uncertain indirect effects to the background.
   A version bump or a lockfile change alone need not trigger every adapter
   before merge. A dependency change known to affect the proof still needs
   its focused check. Count uncertain coverage as pending, never as passed.
4. Confirm the staged tree stayed fixed. If main advances, repeat the comparison,
   quick gate and checks affected by the new delta before a normal push.

### Background verification

In the main merge commit, use the validation fields above. Under
`Validation-gaps`, list each deferred scope, why it can wait, and the job
or verifier covering it. Keep running checks going. The scheduled
[Rust to Lean proofs](../.github/workflows/aeneas.yml) workflow covers
the Aeneas catalogs daily. [Workspace tests](../.github/workflows/ci-workspace.yml)
runs four times daily and includes the Linux release checks. For a target
outside scheduled coverage, start a focused background check and record its
owner, pinned tree and command before merging.

The main publisher tracks each pending result through completion. Check the
run revision includes the merge and the job exercised the recorded scope.
A skip, cancellation or missing result stays pending. Arrange a targeted
rerun if coverage is missing. On failure, report the failing target and
revision, pause dependent merges, and prioritize a tested fix or a targeted
revert. Verify the repair before resuming dependent work.

### Finding affected proofs

For several checked branches, run
`scripts/changed-proofs.py --batch --staged TESTED_COMMIT_1 TESTED_COMMIT_2`.
This scans the candidate once and prints a JSON array in argument order.
Each object gives the resolved baseline `commit`, the candidate `tree` from
`git write-tree`, and the ordinary single-commit text `report`. Check the tree
against the one you integrate. Run suggested commands in a matching checkout.
Omit `--staged` to include unstaged and untracked inputs (`tree` is then
`null`). Use `--fork PATH` to set the fork in commands, or `--copied` for
the copied-function report. An unresolved commit, index conflict or failed
input read fails the batch. An empty list does not prove input equality.
Review possible effects and apply the appropriate publisher rules above.
