# W32 Rust tool retries

From the repository root on Linux x86-64, use Python 3.11+ with PyArrow
(tested with Python 3.13 and PyArrow 20.0.0), curl, zstd and local Docker.
Use a private scratch directory with room for the 2.28 GB uncompressed
base, Docker copies, crate builds and raw captures. VFS copies can take
several minutes per container. No host package installation is required.

```bash
set -eu
here=$PWD/scripts/gentoo-corpus/debug/retries/W32RustTools
python3 -B "$here/test_w32.py"
work=$(mktemp -d)
echo "$work"
python3 -B "$here/retry.py" fetch "$work"
cd "$work"
python3 -B "$here/retry.py" verify .
for cpv in app-shells/mcfly-0.9.3 \
    app-text/mdbook-0.5.4-r1 \
    dev-python/minify-html-0.18.1 \
    dev-python/vcsgraph-0.3.3 \
    dev-util/fj-cli-0.7.0 \
    dev-vcs/stgit-2.6.1 \
    media-sound/rescrobbled-0.10.1 \
    sys-apps/cyme-3.1.0 \
    sys-fs/inotify-tools-4.26.291
do
    bash "$here/run.sh" "$cpv" "${cpv//\//__}" || echo "failed $cpv" >&2
done
python3 -B "$here/retry.py" report sys-fs__inotify-tools-4.26.291
```

Only fetch needs the network. Start it in a new directory. To retry after a
partial download, keep verified downloads and cache, discard partial files
and use fresh all/, plans/ and seed/ directories. For offline reuse retain
the three Parquet indexes, base.tar, all/, plans/ and seed/ unchanged.
Run from the same checkout. Each run verifies these inputs, imports the
verified base, copies files into a new network-disabled container without
mounts, and removes the container and imported image on exit. Use a local
daemon with no credentials or proxy injection. No pull, install phase,
package tests, application invocation, replay or upload. Cargo runs build
scripts and procedural macros during compilation. Treat captures as untrusted.

## Selection and provenance

The release is kheavey/gentoo-linker-corpus at
74401795299e7be1654b8dd0f72a8b41ab0f639e. With just packages.parquet
and invocations.parquet, run `python3 -B "$here/retry.py" release .`.
All nine CPVs have successful full-build shipped x86-64 ELF links through
ld during compile. All 11 used LLD. A null bfd_exit means no release BFD
attempt. These are candidates to route through BFD. Do not count test,
internal or install-only records (including stgit's repeated output).
Each plan retains the target case IDs and release package row including
the installed dependency snapshot, USE, versions and available binpkg MD5s.

The pilot gentoo-debug/recovery-20261230/w001/part-01 supplies configure.sh
and capture.sh. The two Python helpers in this checkout match its provenance.
objects.parquet locates the base and D-Bus by SHA-256. The tree archive is
checked before extracting the relevant recipes, eclasses, profiles and licenses.
The adjacent debug/sources.py pins kheavey/gentoo-linker-corpus-sources at
d816a027f196fc4fa25e17e3fa50815deac0e394. The retry checks each staged
recipe.json and its file map, selects the non-test release USE configuration
and overlays the indexed tree files (the snapshot's Manifests include extra
EBUILD and MISC lines). Both source and vendored crates are required per CPV.

The source dataset lacks dev-lang/rust-bin-1.99.1. Use the upstream x86_64
GNU rustc, rust-std and cargo XZ components from the 2026-10-15 channel
manifest channel-rust-1.99.1.toml (SHA-256
fb152be80975c194aa5fc684b2aec3a6e14e2b855efe2faa4e5f8ae6e590f463).
inputs.sha256 pins their individual hashes and every other seed download.
The prefix is /opt/rust-bin-1.99.1. The pinned rust.eclass change selects
it directly because the VDB lookup fails even with rustc on PATH. Keep
the VDB honest. This is not a reconstruction of the Gentoo binary package.
Use the base's Python 3.14, gpep517, setuptools and OpenSSL with pinned
wheels for setuptools-rust 1.13.0, semantic-version 2.10.0 and maturin
1.16.0. Use headers and libraries from the corpus dbus-1.16.6 package.
These additions are build inputs outside the installed VDB. Stgit skips
completion and contrib generation because completion runs the new stg.

## Evidence boundary

Keep the complete output directory, including setup and compile logs,
plan.json, effective.json, archives, status, rustc.* (NUL-separated argv),
records/ and store/. A failed attempt may have only logs or partial records.
Use a fresh output directory on retry. The report requires successful compile,
the exact archive multiset from compile-time A, release USE and LDFLAGS,
CFLAGS and CXXFLAGS of -O0 -g -pipe, and the final rustc argument suffix
including opt-level=0, debuginfo=2 and strip=none. The release Cargo layout
is retained. The linker -O1 in LDFLAGS is independent of compiler optimization.
Only a Cargo fingerprint may change in a target path. A matching successful
BFD record is build evidence. It does not certify every native dependency's
compiler argv, complete input ownership, DWARF eligibility or byte replay.

In particular, the inotifytools codegen object identifies rustc 1.99.1 in
DW_AT_producer without literal -O0 and -g. Its generated symbols.o and
another rcgu.o lack compilation units. The current debug/check_capture.py
producer and direct-object requirements therefore prevent acceptance.
Preserve these exclusions. No checker relaxation or metadata rewriting.
