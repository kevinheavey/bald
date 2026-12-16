# Upstream ELF programs

On Linux x86-64 install the packages in the [workflow](../../.github/workflows/upstream-elf.yml)
plus build-essential, pkg-config, curl, Python 3, Perl, bzip2 and xz-utils. From the repository root run

```sh
CARGO_PROFILE_DEV_DEBUG=0 cargo build --locked --no-default-features -p bald-elf
python3 scripts/upstream-elf/run.py target/debug/bald-elf
```

The runner verifies Debian and Toybox source archives against `sources.sha256` on every use,
including cache hits. It uses separate, fresh trees for Bald and LLD. A Clang
linker wrapper records successful links so a compiler falling back to the
system linker cannot silently pass the program count. Tests use upstream
fixtures and expected outputs. Counts track program links. Test coverage varies by program.

Netpbm 11.10.02 must link 322 native utilities per linker. CI runs the stdin
and round-trip tests except the slower ps-*, bmp-quant and gif-quant cases.
At least 77 must pass. With `--full` (or the manual workflow input) at least
214 must pass. Both builds must report every selected test in order with
identical outcomes, including unavailable tests for optional features.

## Selecting projects

Pass a package name with `--project` (repeatable) to run a subset, for example

```sh
python3 scripts/upstream-elf/run.py target/debug/bald-elf --project quickjs --project nauty
```

The default run requires 429 program names per linker across these ten archives.
Shared libraries and dedicated test executables are excluded from the count.

| Package | Programs | Required checks |
| --- | ---: | --- |
| netpbm-free | 322 | Image comparisons described above |
| nauty | 54 | 26 graph pipelines checked by naucompare against shipped answers |
| tiff | 20 | 143 CTest cases including conversion and crop tests |
| giflib | 14 | Upstream regression target, including RGB comparisons |
| cc65 | 12 | Assemble and disassemble fixtures with byte comparisons |
| quickjs | 2 | Ten interpreter scripts, including shared module loading |
| bzip2 | 2 | Compare compressed and decompressed sample files |
| brotli | 1 | 14 round-trip and compatibility cases |
| cmark | 1 | Nine API, rendering and regression cases |
| lzip | 1 | Upstream compression and invalid-input checks |

The cc65 count covers host tools only. GIFLIB includes eight tools that upstream
builds for internal use. The nauty selection keeps the upstream test driver,
comparator and saved outputs, omitting slow enumerations and tests for special
dreadtest builds. CTest cases must pass with the same names under both linkers.

## Nightly projects

Scheduled CI also passes `--extended`. Select **Include the nightly projects**
on a manual run or pass one of these names to `--project` to test it separately.
These projects add 159 programs, bringing the runner total to 588 per linker.
The separate LLVM step brings the nightly total to 613 targets. Commands with
the same name in different packages count separately.

| Package | Programs | Required checks |
| --- | ---: | --- |
| coreutils | 106 | All 67 checks in `coreutils.tests`, including help and version checks |
| toybox | 37 | 774 checks across the standalone commands in `toybox.tests` |
| libsndfile | 10 | 143 CTest cases and a WAV to AIFF round trip with exact PCM comparison |
| libjpeg-turbo | 6 | 662 CTest cases and writing and reading a JPEG comment |

The audio build omits optional external codecs and MPEG support. The JPEG
build disables SIMD so it needs no NASM. Both CTest suites run with each linker.

Coreutils excludes two build helpers and libstdbuf.so. Toybox builds and
tests one command at a time because its build clears the previous test
directory. Each command must have passing tests and the tested executable
must match the recorded link. Upstream skips one sed performance case.

## LLVM MultiSource applications

The nightly and extended manual jobs also run this step. It needs Git, uv and Tcl for SQLite input generation.

```sh
bash scripts/upstream-elf/llvm-applications.sh target/debug/bald-elf
```

A sparse checkout of the pinned LLVM test suite supplies the applications
and test tools. The benchmark harness compiles once, then links the same
objects with Bald and the Rust toolchain’s LLD. All 25 application targets
must pass their upstream lit checks with each linker. Captured inputs stay
in a temporary directory and are removed on exit.
