---
pretty_name: Gentoo linker corpus
license: other
license_name: per-file-upstream-licenses
license_link: https://huggingface.co/datasets/{repo_id}/blob/{revision}/LICENSES.md
tags:
- linker
- elf
- compilers
- gentoo
- reproducibility
size_categories:
- {size_category}
configs:
- config_name: invocations
  default: true
  data_files: invocations.parquet
- config_name: packages
  data_files: packages.parquet
- config_name: objects
  data_files: objects.parquet
- config_name: exclusions
  data_files: exclusions.parquet
- config_name: runtime
  data_files: runtime.parquet
- config_name: test_suites
  data_files: test-suites.parquet
---

# Gentoo linker corpus

Every link performed while building {packages_built:,} Gentoo packages from
source, captured with all of its inputs so that it can be replayed without
the package's build tree, compiler or network. The corpus was made for
developing and testing the [Bald](https://github.com/kevinheavey/bald) linker
and is useful for any ELF linker, compiler or toolchain research.

| | |
| --- | --- |
| Target | Linux x86-64 ELF, glibc |
| Gentoo tree | [`{tree_commit_short}`](https://github.com/gentoo/gentoo/tree/{tree_commit}) |
| Stage | `{stage3}` |
| Profile | `default/linux/amd64/23.0` |
| Compiler | GCC {gcc_version}, `CFLAGS="-O2 -pipe"`, no debug info, LTO only where a package enables it |
| Reference linkers | LLD {lld_version} (default), GNU ld {bfd_version} (fallback) |
| Packages attempted | {packages:,} |
| Packages built | {packages_built:,} |
| Links (cases) | {cases:,} |
| Unique input files | {objects:,} ({unique_gb:.1f} GB, {stored_gb:.1f} GB compressed) |

## What a case is

One row of `invocations.parquet` is one execution of the linker: the exact
argument list (after the compiler driver's expansion), the working directory,
every file the linker read (objects, archives, thin archive members, shared
libraries, linker scripts, version scripts, response files) with its SHA-256,
the symlinks met on the way to it, the environment variables the linker
reads (`env`: `LD_RUN_PATH`, `LDEMULATION`, `GNUTARGET`, and the GCC driver's
`COLLECT_GCC`, `COLLECT_GCC_OPTIONS` and `COLLECT_LTO_WRAPPER`, plus
`COMPILER_PATH`, `GCC_EXEC_PREFIX`, `LIBRARY_PATH`, `OFFLOAD_TARGET_NAMES`
and `OFFLOAD_TARGET_DEFAULT` when recorded), and the
reference outcome: exit status, diagnostics, output type, output SHA-256 and
GNU build ID. GNU ld cases list `/etc/ld.so.conf` among their inputs: GNU ld
searches the directories it names for shared inputs' own dependencies.

`role` says what the link was for:

| role | meaning |
| --- | --- |
| `shipped` | successful link matching an installed ELF build ID, including temporary names such as Go’s `a.out` |
| `configure-probe` | probable configuration test by filename or directory, after checking for an installed build ID |
| `relocatable` | `ld -r` |
| `test`, `build-internal` | everything else |

`origin` is `full-build` for the package build every case comes from by
default, and `test-build` for links from building the package again with
`USE=test` and `FEATURES=test` before running its test suite (the reference
arm of `test-suites.parquet`'s runs): test programs and helpers the normal
build does not link. A test-build link identical to a full-build one is
listed once, as full-build.

`machine` is the target: the ELF machine of the first ELF input (an
archive's first ELF member), `amdgpu` for GPU device-code LTO links whose
inputs are all bitcode, and `unknown` when no input is ELF. ROCm packages
link tens of thousands of AMDGPU device-code objects (rocBLAS alone about
90,000); filter on `machine` to study host links only.

Every published case was restored into an empty sandbox (no build tree, no
host libraries, no network) and relinked with its reference linker. Successful
links reproduced the recorded output byte for byte (`replay_status =
identical`); failing links failed with the same first error
(`same-failure`).

Packages were built with LLD as the system linker. A package that failed to
build was rebuilt with GNU ld; both attempts' links are kept (`attempt`).

## Files

| File | Contents |
| --- | --- |
| `invocations.parquet` | one row per case, inputs nested |
| `packages.parquet` | package version, keyword, effective USE flags, flags, build results, dependency versions and USE |
| `objects.parquet` | SHA-256 → pack, byte offset and size of the stored object |
| `exclusions.parquet` | cases, packages and runtime roots left out, with reasons |
| `runtime.parquet` | per startup-checked package: its runtime root's objects, where its shipped outputs go, and the reference linker's probe results |
| `test-suites.parquet` | per sampled package: test-suite outcome with the reference linker and with Bald |
| `data/pack-*.tar` | plain tar files; each member `<sha256>.zst` is one object compressed with Zstandard: a link input, or a runtime root's base tar or binary package |
| `tools/fetch-case.py`, `tools/replay.py`, `tools/runtime-root.py` | fetch, replay and startup-check scripts |
| `SHA256SUMS` | checksums of everything above |

Each object is stored once. Objects used by many packages are in the first
packs; the rest are grouped by package. An object can be fetched on its own
with an HTTP range request (`offset`, `stored_size`), so one case or package
needs neither the whole corpus nor an account.

## Reproducing a case

```sh
base=https://huggingface.co/datasets/{repo_id}/resolve/{revision}
curl -fLO "$base/tools/fetch-case.py"; curl -fLO "$base/tools/replay.py"
# needs Python 3.11+, uv, zstd and bubblewrap
uv run fetch-case.py --base "$base" --out corpus {example_case}
python3 replay.py --store corpus/store --linker /path/to/ld.lld corpus/cases
```

`fetch-case.py --package {example_package}` fetches every case of a package.
`replay.py` runs any linker (with `--argv0` choosing the flavour it sees) in a
bubblewrap sandbox containing only the case's files, at their original
absolute paths, and reports `linked`, `same-failure`, `different-failure` or
`exit-mismatch`. To fetch everything, download the whole repository.

Cases with `needs_base` are GCC LTO links: GNU ld's GCC plugin reruns the
compiler (`lto-wrapper`, the `gcc` driver, `lto1`, `as`, `make`), which is not
a link input. To replay them, `fetch-case.py --base-root corpus/base` also
downloads the base system (one large tar object, the same one
`runtime.parquet` uses) and unpacks it, and `replay.py --base corpus/base`
takes the compiler from there, read-only, at its original paths.

Anonymous downloads are rate limited by the Hub (a few thousand requests per
five minutes); `fetch-case.py` merges nearby objects into one range request
and waits when told to.

## Checking that relinked programs start

For {runtime_packages:,} packages whose shipped programs and libraries were linked here,
`runtime.parquet` describes a runtime root: the base system (one tar of the
build root without its caches), the Gentoo binary packages of the
dependencies the shipped files need at run time, and the package's own
binary package. `runtime-root.py` rebuilds that root, puts your linker's
outputs at their installed paths, and runs every program with `--version`
and `--help` and loads every shared library with `RTLD_NOW`, in a read-only
sandbox without network, comparing exit status and output with the reference
linker's:

Some binary packages saved the build machine's kernel release in their
recorded ebuild environment (`metadata/environment.bz2`, from Gentoo's
`linux-info` eclass). Those packages are published with the value replaced
by `<kernel-release>` and their `Manifest` updated; their installed files
are unchanged.

```sh
uv run fetch-case.py --base "$base" --out corpus --package {runtime_example}
python3 replay.py --store corpus/store --linker /path/to/linker --keep-outputs corpus/mine corpus/cases
uv run runtime-root.py --base "$base" --out corpus --package {runtime_example} --outputs corpus/mine --probe
```

This is a smoke check, not a test suite: it catches outputs that do not load,
crash at startup or behave differently on their first instructions. Probes
whose reference result varied between runs are marked `reference_flaky`.

## Package test suites

`test-suites.parquet` records package builds and test phases with the
reference linker and Bald. Each pair starts from the same dependencies
and uses the same linker name and flags. The initial run sampled 250
packages with seed 20261216 from a pool of 4,417. Later runs expanded the
coverage and repeated some packages. Use the run label and Bald revision
to distinguish attempts. The Parquet schema metadata records the selection
for each run.

Check the two build and test exits alongside any available evidence of
execution. A zero exit can mean no tests ran. The same result in both
arms can include shared failures. Per-test counts cover the cases the
collector could identify. A package can also report its own totals,
sometimes for several different units. Where present, `*_harness_reports`
preserves those summaries separately and `*_failure_despite_zero` flags
failures hidden by a zero exit. Compare the same unit on both sides.
A JUnit file can classify a non-strict unexpected pass as a pass and an
expected failure as a skip. The retry fields describe only the second
test phase. A missing or skipped suspect can leave a retry inconclusive. Older rows may lack these fields.
CTest can count a missing program as failed. `*_ctest_not_run` identifies this subset of the
failure count when a complete schedule is available. If no tests start, that schedule alone
does not establish test activity.

## How it was built

Each package was built in a disposable overlay root over the pinned stage3,
with dependencies from Gentoo's official binary package host where it had
them and from source otherwise. Only the package itself was built with the
linker shim, which ran the reference linker with `--dependency-file` and
copied every input before the build could delete it. Gentoo's own
configuration was used unchanged except for `scripts/gentoo-corpus/base-portage/`:
`dev-lang/ghc-9.0.2`, which the stable Haskell packages need, does not build
with GCC 16 as shipped, so it got two small source patches, three
`-Wno-error=` flags and a serial `make`. Some Qt and KDE desktop packages
could not be resolved with the profile's default USE (their binary
dependencies were built against a `dev-qt/qtbase` with OpenGL, Wayland and X);
they were built last with `package.use/corpus-qt-desktop`, and binary
packages whose dependencies still disagreed were built from source. Every
package's resolved USE is in its plan. The build scripts are in
the Bald repository under
[`scripts/gentoo-corpus/`](https://github.com/kevinheavey/bald/tree/main/scripts/gentoo-corpus).

## Licenses

Every input file was installed by a Gentoo package or produced while building
one. `invocations.parquet` names each input's owning package (`owner`), and
`packages.parquet` gives each package's `LICENSE`. Only packages accepted by
`ACCEPT_LICENSE="-* @FREE"` were built, and cases with an input from a package
with `RESTRICT=bindist` or `RESTRICT=mirror` are excluded. Cases and runtime roots whose objects record the build
machine's kernel release or version (`uname`, compiled into some programs'
banners and config modules) are also left out ("embeds build-host details").
Corresponding sources for every
copyleft-licensed package, including every package in a published runtime
root (the base system's packages among them), are in
[{sources_repo_id}](https://huggingface.co/datasets/{sources_repo_id}). See
`LICENSES.md` for the license texts.

## Coverage and exclusions

{coverage}
