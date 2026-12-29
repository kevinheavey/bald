# BuildTools retries

Generate one overlay per exact CPV for the public
`gentoo-debug/recovery-20261229-b/w001/part-01/build/capture.sh` driver.
Use Python 3.11+ with PyArrow and a fresh directory outside Git. Run from
the repository root. The source worker is extracted from its own pinned tip.
The release indexes are SHA-256 checked before parsing. The staged manifests
are pinned to that worker's serialization, including the exact ebuild,
Manifest, files directory, USE and archive. No ebuild is sourced on the host.

```bash
set -euo pipefail
bt=scripts/gentoo-corpus/debug/retries/BuildTools
work=$(mktemp -d)
echo "$work"
git fetch --no-tags origin refs/heads/codex/ready/corpus/Gentoo29Source
git show c177c31531f186333ab6e3cf74210fbf1e4e1ebb:scripts/gentoo-corpus/debug/sources.py >"$work/sources.py"
rev=ccdc15369331c3f30017552b19ee2e2250848f6e
url=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/$rev
for f in packages invocations; do
    curl -qfsSL --retry 3 "$url/$f.parquet" -o "$work/$f.parquet"
done
cpvs=(app-admin/apachetop-0.23.2 app-admin/logsentry-1.1.1-r3 app-admin/testdisk-7.2-r1
      app-misc/screen-4.9.1-r2 dev-build/libtool-2.5.4 games-engines/frotz-2.55-r1
      sci-mathematics/lpsolve-5.5.2.14)
python3 "$work/sources.py" --cache "$work/cache" --out "$work/stage" "${cpvs[@]}"
inputs=("$work/stage" "$work/packages.parquet" "$work/invocations.parquet")
python3 -B "$bt/test_buildtools.py" "${inputs[@]}"
python3 "$bt/generate.py" "${inputs[@]}" "$work/seeds"
```

The source worker pins `kheavey/gentoo-linker-corpus-sources` at
`d816a027f196fc4fa25e17e3fa50815deac0e394`. Reuse its cache with
`--offline` and a fresh stage. Each generated retry.json includes all
release link IDs, paths, phases, roles and exits, plus a selection of the
release VDB (compiler, linker, libc and relevant dependencies, with USE,
slots, build times and binary package digests where recorded). The VDB
describes installed packages, not a minimal dependency graph.

## Coordinator

Use the local configured image for the CPV, with the full Gentoo tree
`57dec8dc002a965c647f8d7acd4ffb459e7a31fc`, release dependencies, public
shard /seed helpers and capture shim already installed by configure.sh.
Keep the base and dependency layers immutable. Use rootless Docker without
credentials. To use a single prepared image for the batch, set IMAGE to
its local ID. For different dependency layers run the loop body separately
with the corresponding IMAGE. The runner never pulls or mounts host paths.

```bash
: "${IMAGE:?set the configured local image ID}"
for cpv in "${cpvs[@]}"; do
    bash "$bt/run.sh" "$IMAGE" "$work/seeds/$cpv" "$work/${cpv//\//__}"
done
```

The runner replaces /seed/compile.sh and packages in a fresh offline
container, checks the tree subset and archive, then invokes capture.sh.
The output keeps raw records, store, effective.json and retry.json.
Run `python3 "$bt/candidates.py" OUTPUT` to repeat selection. It requires
successful BFD links by phase and full output path, checks USE, LDFLAGS and
debug flags, and reports VDB differences. Review differences including
missing runtime packages before accepting results. Retain exclusions.
Candidates still require the coordinator's direct-object DWARF, producer,
replay, packaging, notice and validation checks. Release roles describe
baseline evidence only. Do not infer installation from this compile run.

## Differences and offline evidence

The shard baseline requests `-O0 -g -pipe` for C and C++. Append the
shard's `-g3 -fno-eliminate-unused-debug-symbols -fno-eliminate-unused-debug-types`
to retain units with conditional or unused definitions. Keep release LDFLAGS,
set each declared USE switch from the exact release row, and keep all pinned
ebuild changes. These are empirical retry choices. No failed coordinator
logs were available to establish the original failure for every CPV.

| CPV | Retry and exclusions | Direct .o occurrences in trial |
| --- | --- | --- |
| app-admin/apachetop-0.23.2 | Compile apachetop with pcre, readline and ncurses. Ignore configure probes. | 11 |
| app-admin/logsentry-1.1.1-r3 | Run clean install into the Portage image. src_compile is empty and the linux install rule links src/logtail. No merge. | 1 |
| app-admin/testdisk-7.2-r1 | Compile testdisk, photorec and fidentify with sudo and zlib. Keep the r1 patches and disabled GUI, JPEG and NTFS. | 125, 465, 359 |
| app-misc/screen-4.9.1-r2 | Compile screen with PAM, ebuild gnu17 and generated headers. Leave the unrelated debug USE switch off. | 38 |
| dev-build/libtool-2.5.4 | All 34 release links were probes. Request the bundled libltdl/libltdl.la make target after compile with its install rpath variable set to /usr/lib64 so Libtool emits a DSO. Keep --disable-ltdl-install. Count only libltdl.so.7.3.3 as build-internal. Never claim a shipped match. | 9 |
| games-engines/frotz-2.55-r1 | Explicit Portage user patch removes the appended -O3 and passes the existing common/main.o ahead of the original archives for dfrotz and frotz. Preserve archive order and ncursesw. Skip the duplicate install relink. | 1, 1 |
| sci-mathematics/lpsolve-5.5.2.14 | Keep the ebuild's ccc flag substitution and two patches. Take liblpsolve55.so and lp_solve only. Exclude both platform and both isnan helpers. | 27, 28 |

Trial environment was disposable x86-64 Debian bookworm containers with
network disabled, GCC 12.2, BFD 2.40 and the verified release archives.
A forwarding ld wrapper checked .debug_info with readelf on direct .o
arguments outside system directories before linking, including temporary
compiler outputs. All listed objects passed. Counts include repeated inputs
across links. No application tests. Trials used manual configure/make
equivalents with the Gentoo patch lists, not Portage or the release VDB.
Logsentry used the linux make rule with linker flags in CC and disposable
install paths. Screen built the binary without documentation and packaging.
TestDisk used --enable-sudo without installing sudo. Libtool used the
distributed configure files with refreshed timestamps and the explicit
library target, bypassing autoreconf and the Portage hook. Frotz used the
included patch after the two ebuild patches. These checks do not certify
Gentoo GCC 16 builds, the hook, captures or byte-identical replays.
