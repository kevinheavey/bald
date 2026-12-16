# Upstream ELF programs

On Linux x86-64 install the packages in the [workflow](../../.github/workflows/upstream-elf.yml)
plus build-essential, pkg-config, curl, Python 3.11+, Perl, bzip2 and xz-utils.
Use CMake 3.21+ for CTest JUnit reports. From the repository root run

```sh
CARGO_PROFILE_DEV_DEBUG=0 cargo build --locked --no-default-features -p bald-elf
python3 scripts/upstream-elf/run.py target/debug/bald-elf
```

The runner checks source archives against `sources.sha256` before adding them to
the cache and on every cache hit. Each linker gets a fresh source tree.
Build and test commands have a ten-minute timeout. The runner stops the
command's process group on timeout and shows the end of its log.

## What counts as a linked program

The runner builds a [Rust linker driver](../../crates/bald-validate/examples/upstream-elf/main.rs)
as a test-only example of `bald-validate` and gives Clang its path.
The driver hashes executables with `sha2` and invokes the linkers as
separate processes. After each successful executable link
the driver checks the ELF architecture, file type and entry point, then
records the path and SHA-256 digest under a file lock. After the tests, every
path in [programs.json](programs.json) must have a matching link record for
that build and still contain the recorded executable. Each linker is checked
against its own outputs. Configure probes and helpers cannot fill a missing
program's place.

Tests use upstream fixtures and expected outputs. Counts track program links.
Test coverage varies by program. CTest projects require a JUnit report with
distinct passing test names, no skips and the same names for both linkers.

## Independent validation

The runner also builds [bald-validate](../../crates/bald-validate/README.md).
For each listed Bald executable the Rust driver runs
`bald-validate --json --invocation` in the link directory, with the same
linker arguments, before Clang removes temporary objects. The Bald command
explicitly selects `--no-incremental` to match the cold layout used throughout
this suite. LLD is the reference for upstream tests. The validator checks
Bald's outputs against their own inputs.

CI reports linked targets, validator results and upstream checks separately.
Only `verified` counts toward validator coverage. An `unsupported` result is
reported with its reason and leaves the checks running. CI passes
`--require-verified` so any unsupported program fails the job after the
summary and per-program results are written. Omit the flag locally to
survey coverage on a different toolchain. Contradictions and
validator errors, including invalid inputs, malformed reports and inconsistent
exit codes, fail the run after the upstream checks. Missing links, missing
validator records and failed upstream tests remain hard failures.

CI uploads the per-program results as an `upstream-validation` artifact.
Local results go to `target/upstream-validation/packages.json` (override
with `--report`) and `target/upstream-validation/llvm.json`. Each file lists
completed projects, executable digests, validation outcomes and diagnostics.
The upstream result is recorded at project level because individual runtime
coverage varies.

Run the harness regression tests independently of the source archives with

```sh
python3 -m unittest discover -s scripts/upstream-elf -v
```

Netpbm 11.10.02 must link 322 native utilities per linker. CI runs the stdin
and round-trip tests except the slower ps-*, bmp-quant and gif-quant cases.
At least 77 must pass. With `--full` (or the manual workflow input) at least
214 must pass. Both builds must report every selected test in order with
identical outcomes, including unavailable tests for optional features.

## Testing whether the validator detects wrong links

Nightly and extended manual runs enable mutation testing. For a local run
with the same checks, set `UPSTREAM_MUTATIONS=1` on either runner.
This builds the driver and validator with the optimized `ci-test` profile
to amortize compilation across the campaign. The linker path is unchanged.

```sh
UPSTREAM_MUTATIONS=1 python3 scripts/upstream-elf/run.py target/debug/bald-elf --project tiff
UPSTREAM_MUTATIONS=1 bash scripts/upstream-elf/llvm-applications.sh target/debug/bald-elf
```

After the regular CLI verifies a target, the [Rust driver](../../crates/bald-validate/examples/upstream-elf/mutations.rs)
captures its invocation while the inputs still exist. It pins the original
build ID as a literal when present and requires the clean executable to
verify again with that policy. This prevents a stale checksum from
accounting for a detection. Each trial changes a fresh in-memory copy and
calls `bald_validate::validate_invocation` with the same captured inputs.
Only original executables reach the upstream tests.

The driver samples at most one case per family per executable. Words of the
original SHA-256 select starting positions in the function and table scans.
The same executable gives the same edits. The validator's answers never
influence site selection.

| Family | Deliberate error |
| --- | --- |
| `call_target` | Redirect a decoded direct call to another call's destination. |
| `rodata_reference` | Redirect a RIP-relative LEA to another referenced address in `.rodata`. |
| `entry_and_symbols` | Set the entry point to main and exchange the addresses of `main` and `_start` in the symbol table. |
| `load_permissions` | Make an executable load segment writable. |
| `import_pair` | Exchange two PLT relocation symbol indices while leaving the slots in place. |
| `relative_pointers` | Exchange relative relocation addends and their matching initial pointer values. |
| `unwind_index` | Swap two unwind record references, leaving the lookup keys sorted. |

The [coordinated mutations](../../crates/bald-validate/examples/upstream-elf/mutations/coordinated.rs)
exercise cases where several pieces of the executable agree with each other
but disagree with the link inputs.

| Family | Deliberate error |
| --- | --- |
| `startup_target` | Keep the entry point intact. Exchange the addresses and sizes of `main` and another function, then redirect the startup instruction that passes `main` to libc. |
| `frame_range` | Move a frame description's starting PC and lookup key forward one byte, shortening the range to preserve its end. |
| `versioned_imports` | Swap the names and version indices of two global function imports with different required versions. |
| `lazy_binding` | Exchange two PLT stubs' target slots and resolver indices, then update both GOT slots to point back to their new stubs. |
| `startup_arrays` | Reverse the roles of equal-sized constructor and destructor arrays by exchanging their section names, types and dynamic pointers. |

The job summary and JSON reports separate these trials from clean link
coverage. Each program records its original digest, fixed build ID, file
offsets, before and after bytes in hex, and first diagnostic. A coordinated
edit counts as one trial. Only a contradiction counts as detected. A
verified mutation survived. Unsupported results are inconclusive. Missing
sites are marked `not_applicable` and excluded from the number tried.

Mutation runs fail after reporting any survivor, inconclusive trial, failed
control or incomplete evidence. A program must have at least one trial.
The score measures these particular edits. Several executables can share
the same startup code, and the trials do not measure detection of arbitrary
linker bugs or establish runtime behavior.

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
dreadtest builds.

## Nightly projects

Scheduled CI also passes `--extended`. Select **Include the nightly projects**
on a manual run or pass one of these names to `--project` to test it separately.
These projects add 159 programs, bringing the runner total to 588 per linker.
The separate LLVM step brings the nightly total to 613 targets. Commands with
the same name in different packages count separately.

| Package | Programs | Required checks |
| --- | ---: | --- |
| coreutils | 106 | All 67 checks in `coreutils.tests`, including help and version checks |
| toybox | 37 | 774 checks across the standalone commands in `programs.json` |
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
objects with Bald and the Rust toolchain’s LLD. Application replay uses the
joined spelling of `--hash-style` and drops Ninja’s dependency file output
for both linkers. The same Rust driver validates each Bald replay before
running lit. All 25 application targets
must pass their upstream lit checks with each linker. Captured inputs stay
in a temporary directory and are removed on exit.
