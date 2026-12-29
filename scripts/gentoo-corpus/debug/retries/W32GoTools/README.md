# W32 Go compiler retries

From the Bald root on Linux amd64, use Python 3.12 with PyArrow, curl, zstd,
GNU readelf and a disposable local Docker daemon. Use a fresh private cache
outside Git with one writer. Keep it for repeat runs. Use a clean Docker
configuration without credentials or proxy injection.

```bash
set -euo pipefail
go_retry=scripts/gentoo-corpus/debug/retries/W32GoTools
work=$(mktemp -d)
echo "$work"
python3 -B "$go_retry/test_w32_go_tools.py"
python3 -B "$go_retry/seed.py" "$work/cache" --fetch
# Offline from here. Use a fresh output for every attempt.
bash "$go_retry/run.sh" "$work/cache" "$work/run"
for pkg in "$work/run/"*__*; do python3 -B "$go_retry/verify.py" "$pkg"; done
```

For staging alone use `python3 -B "$go_retry/seed.py" "$work/cache" --stage "$work/plan"`.
Only fetch accesses the public datasets and upstream archives. The runner
filters the checked base, imports a temporary image and copies files into a
new networkless container per CPV. It runs the pilot's ebuild clean compile
only. Git-bug runs its build-time code generators. No tests, application
launches, mounts, package installs on the host or uploads.

## Selection

Use kheavey/gentoo-linker-corpus at 74401795299e7be1654b8dd0f72a8b41ab0f639e,
gentoo-debug/recovery-20261230/w001/part-01. Its pinned SHA256SUMS authenticates
provenance.json, the build helpers and, through provenance, the root Parquet
indexes and base. Join packages and invocations by exact CPV. All three
successful full builds used LLD. A shipped x86-64 external link establishes
a native opportunity even with a null bfd_exit. Ignore probes, test builds
and internal links.

| CPV | Shipped release case | Phase | Decision |
| --- | --- | --- | --- |
| app-editors/micro-2.0.15 | da840564a328924521f20d9c | install | Skip. All eight full-build invocations are install-only. |
| dev-db/rqlite-9.4.1 | 50c55a8652b2bb471eae623a | compile | Retry rqlited. The other two commands have no published shipped link. |
| dev-util/git-bug-0.12.0 | e14f11b2b1d48020b7039061 | compile | Retry git-bug. Exclude generator links. |

All three list dev-lang/go-1.27.4, BINPKGMD5 6f2572dd49a44be847a4f3106f7aa70b.
Use the same version from upstream go1.27.4.linux-amd64.tar.gz, SHA-256
7226736c2339719cda28fbf3a54d71aa63bcefe376e98cef00034268dab24840
from the [Go download index](https://go.dev/dl/?mode=json&include=all).
This substitutes an upstream compiler for the Gentoo binary package and
does not create a VDB entry. Go toolchain downloads and module lookups are
disabled. The exact non-test USE configuration at kheavey/gentoo-linker-corpus-sources
d816a027f196fc4fa25e17e3fa50815deac0e394 supplies each source and vendor
pair through ../../sources.py. The pilot tree supplies the original ebuild,
Manifest, profile and eclasses. See recipe.json and release.json per CPV.

The guest Go wrapper sets cgo flags even for rqlite's custom unpack phase,
which leaves Go defaults in the release. Remove git-bug's explicit -s -w
while retaining both version assignments. The GCC wrapper appends -O0 -g
after package directives and logs its final compile arguments. These flags
apply to native compilation. Go optimization defaults remain in effect.

## Interpreting results

Keep build.log, corpus/status, corpus/archives, corpus/effective.json,
corpus/cc.log, records and store together. A compile failure can leave only
partial records. The runner returns failure if either build or check fails.
The check compares effective A with the exact two filenames, checks USE,
CFLAGS, CXXFLAGS and LDFLAGS, and checks the trailing compiler options.
It requires a successful unstripped BFD compile link matching the release
Go work subdirectory (b235 for rqlited, b001 for git-bug). The random
go-build number changes. Probe outputs under go-link-* and generator
executables do not qualify. Additional rqlite links are local candidates
only. Do not infer shipped status from their names.

The initial retry built both packages but cgo supplied
`-gno-record-gcc-switches`. Producer verification rejected the bare GCC
version despite the compile log. The corrected wrapper restores
`-grecord-gcc-switches` before the final flags. The checker rehashes
numbered native go-link objects and applies ../../check_capture.py's
DWARF producer check to C units. It lists gcc_amd64.S separately because
GNU AS 2.47.0 records no optimization flags. Its driver arguments remain
in cc.log. It reports the empty sqlite3_opt_unlock_notify.c
object separately. That file is disabled by its preprocessor guard.

These are raw captures. The generic checker classifies a.out as a probe,
requires every direct object to have debug producers and expects native
compiler options that Go's own go.o does not supply. No claim of generic
acceptance, replay, notice review or packaging. Keep the failed /dev/null
linker probes in the raw records.
