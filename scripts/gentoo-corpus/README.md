# Gentoo linker corpus scripts

These scripts implement the [Gentoo ELF linker corpus plan](../../clanker-docs/gentoo-linker-corpus.md).
They build Gentoo packages in disposable roots, capture every link with all of its
inputs, check that each capture replays, and assemble the public dataset. All
bulk data stays outside Git, under a work directory (`/root/gentoo-corpus` by
default).

| Script | Runs | Purpose |
| --- | --- | --- |
| `ld-capture.py` | in build roots | linker shim: selects LLD or GNU ld, records the invocation, stores inputs by SHA-256 |
| `build-one.sh` | in build roots | installs dependencies, builds one package with LLD, retries with GNU ld |
| `install-deps.py` | in build roots | dependency install with Portage's USE suggestions applied |
| `collect.py` | in build roots | installed packages, input owners, the package's ELF build IDs |
| `select-packages.py` | in the base root | one version per category/package, with reasons for the rest |
| `run-builds.py` | host | schedules builds in overlay roots under systemd-nspawn |
| `replay.py` | host | restores cases into an empty bubblewrap sandbox and relinks them |
| `replay-results.sh` | host | reference-replays every finished package |
| `backfill-records.py` | host | updates records captured by an older shim |
| `build-dataset.py` | host | Parquet indexes, tar packs, dataset card, licenses |
| `build-sources.py` | host | corresponding sources for copyleft packages (separate dataset) |
| `fetch-case.py` | anywhere | downloads cases from the published dataset by HTTP range requests |

## Set up a host

Needs root, systemd-nspawn (`systemd-container`), bubblewrap, patchelf, zstd,
uv and about 300 GB of free disk for a pilot.

1. Download and verify a stage3 and a Gentoo repository snapshot
   (`releases/amd64/autobuilds/latest-stage3-amd64-openrc.txt`,
   `snapshots/gentoo-latest.tar.xz` and their signatures).
2. Extract the stage3 to `WORK/base` and the snapshot to
   `WORK/base/var/db/repos/gentoo`. Record `metadata/timestamp.commit`.
3. Append the corpus settings to `WORK/base/etc/portage/make.conf`:
   `ACCEPT_LICENSE="-* @FREE"`, `FEATURES="getbinpkg buildpkg -news parallel-fetch"`,
   `--binpkg-respect-use=y --with-bdeps=y` and the shared `DISTDIR` and `PKGDIR`.
   Do not enable `binpkg-request-signature`: locally built dependency packages
   are unsigned. The binhost's own packages are still verified
   (`verify-signature = true` in `binrepos.conf`). Set that file's `location`
   to `/var/cache/binpkgs/binhost-gentoo` so downloaded dependencies land in the
   shared `PKGDIR` mount and survive the job (the smoke check reinstalls them).
4. In the base, run `getuto` and install `llvm-core/lld`, `app-portage/portage-utils`
   and `app-portage/gentoolkit` from the binhost.
5. Install the shim. `run-builds.py` copies the in-root scripts to
   `/usr/lib/corpus/`, but the symlinks and permissions are made once:
   - link `ld`, `ld.bfd`, `ld.lld` and `x86_64-pc-linux-gnu-ld` to
     `/usr/lib/corpus/ld-capture` in both `/usr/libexec/gcc/x86_64-pc-linux-gnu/16/`
     and `/usr/local/bin/`;
   - write `SANDBOX_WRITE="/corpus/"` to `/etc/sandbox.d/90corpus`;
   - create `/corpus/{records,store,hcache}`. Make them and the 256
     two-hex-digit subdirectories of `WORK/store` and `/corpus/hcache` mode
     1777, because builds run as the `portage` user.

6. Copy `base-portage/` over `WORK/base/etc/portage/` (`cp -r`). It holds the
   few per-package fixes the stage3's GCC needs: GHC 9.0.2 (needed by the
   stable Haskell packages) gets two source patches, `-Wno-error=` flags and a
   serial `make`. Leave out `package.use/corpus-qt-desktop` until the main run
   has finished: it is for a last pass over the Qt/KDE packages whose
   dependencies did not resolve with the profile's USE (`run-builds.py
   --packages`, after moving their first results aside).

## Build, replay, assemble

```sh
systemd-nspawn -q --register=no -D WORK/base python3 /usr/lib/corpus/select-packages.py \
    > WORK/results/selection.jsonl
systemd-run --user --scope -p MemoryMax=200G \
    scripts/gentoo-corpus/run-builds.py --results WORK/pilot --sample 300 --workers 24 --jobs 8
scripts/gentoo-corpus/replay-results.sh WORK/pilot
scripts/gentoo-corpus/build-dataset.py --results WORK/pilot --out WORK/dataset \
    --tree-commit COMMIT
scripts/gentoo-corpus/build-sources.py --dataset WORK/dataset --results WORK/pilot \
    --out WORK/dataset-sources --tree-commit COMMIT
```

`run-builds.py` resumes: finished packages (`done.json`) are skipped. Stop a run
with `systemctl --user stop UNIT.scope`. Then unmount anything left under
`WORK/jobs/` and delete it.

## Smoke-check the outputs

```sh
scripts/gentoo-corpus/smoke-check.py --results WORK/full --linker /path/to/bald --workers 4
scripts/gentoo-corpus/smoke-loop.sh WORK/full /path/to/bald 4   # rerun every 15 min during a build run
```

Each build keeps its installed target as a binpkg (`records/target-pkg`, only
when it ships linked ELF files, at most 512 MiB). The base's binhost cache
lives in the shared `WORK/binpkgs/binhost-gentoo`, so dependency binpkgs stay
around too; `smoke-check.py` fetches any that predate it from the official
binhost by version and USE. Per package it relinks the installed outputs with
the reference linker and with `--linker`, rebuilds the runtime root from
binpkgs (only the packages providing the target's required sonames, and
theirs in turn, from the indexes' `PROVIDES`/`REQUIRES`; libraries loaded with
`dlopen` and data files from dependencies are not there), runs each program with `--version` and `--help` and loads each
library with `RTLD_NOW`, read-only and offline, and compares exit status and
output between the two arms. Differences are rerun with the reference outputs
to tell linker differences from flaky programs. Results go to
`pkgs/*/smoke-LABEL.json`. Package test suites are not run.

`build-dataset.py` publishes these runtime roots (`runtime.parquet`): the base
root as one tar object, the same dependency binpkgs (`runtime_plan` in
`smoke-check.py`) and the target binpkg, plus the reference arm's probe
results, so `tools/runtime-root.py` reruns the check from the dataset alone.
`build-sources.py` then covers every package in a published root, the base
root's included. Keep `WORK/binpkgs` (including `binhost-gentoo`) until the
dataset is built: the official binhost drops old versions.

## Capture notes

- The shim adds `--dependency-file` to every link. For a failed link without a
  dependency file, it reruns LLD with `--reproduce`, or GNU ld with `--trace`,
  to list what was read.
- Every symlink met while resolving an input path is recorded, including
  directory links such as `/lib64 -> usr/lib64`. Replay recreates them after the
  regular files.
- Thin archive members are added as inputs. Response files are stored, and they
  are expanded to find the output path and `-plugin` arguments. GNU ld loads
  GCC's LTO plugin, so it is stored as an input too.
- Replay runs the linker from a bundle under `/corpus-tool` whose interpreter is
  patched with patchelf. It does not use `ld.so --library-path`: Bald reads
  `/proc/self/cmdline`, which would then include the loader's arguments.
- GCC LTO links (inputs with `.gnu.lto_*` sections) rerun GCC through the plugin, so
  the shim records `COLLECT_GCC`, `COLLECT_GCC_OPTIONS` and `COLLECT_LTO_WRAPPER`, and
  `replay.py` binds the driver, `lto-wrapper`, `lto1`, `as`, `make` and their libraries
  from `--base` into the sandbox. Files the compiler reads besides the linker's inputs
  (an `.incbin` operand in inline assembly) are not captured, so such links cannot replay.
