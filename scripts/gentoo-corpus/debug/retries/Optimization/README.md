# Optimization retry

Run from the repository root on Linux amd64 with Docker, Python 3.11+
and pyarrow, GNU tar, curl, zstd and GNU readelf. Use a new private scratch
directory outside Git. Only the fetch step needs public HTTPS.

```sh
set -eu
r=scripts/gentoo-corpus/debug/retries/Optimization
w=$(mktemp -d)
bash "$r/fetch.sh" "$w/cache"
python3 -B "$r/retry.py" "$w/cache" --run "$w/run"
python3 -B "$r/evidence.py" "$w/run"
python3 -B "$r/test_optimization.py"
```

The runner verifies the release base, Gentoo tree, packages table and pilot
scripts from kheavey/gentoo-linker-corpus at
74401795299e7be1654b8dd0f72a8b41ab0f639e
(gentoo-debug/recovery-20261230/w001/part-01). It uses sources.Release
at d816a027f196fc4fa25e17e3fa50815deac0e394 to match the release USE,
ebuild and distfile, and checks the package files against the source index.
The pinned Git tree supplies thin Manifests. GMP restricts binary
distribution only without cpudetection, enabled in the selected row.

release.json retains both post-install inventories. Before compilation,
LegacyC/vdb.py checks all 304 original packages and their USE, SLOT,
BUILD_TIME and BINPKGMD5, using the pps-tools inventory minus the target.
The other 303 entries must also match the GMP inventory minus rebuilt GMP.
No packages are installed. Each clean compile runs inside a fresh filtered
base with networking disabled, copied inputs and no host mounts.

The pinned pilot capture.sh records A during compile and restores it to
effective.json. flags.sh supplies make command-line assignments through
MAKEFLAGS only during compile. The GMP ebuild calls strip-flags whose
allowlist excludes -O0 and falls back to -O2. Preserve its C-only gnu17.
The PPS Makefile appends -O2. Keep its warning, feature, debugging and PIC
options. Read the actual options from the direct objects in evidence.json.

Only the named compile links are candidates. Other GMP links including
libgmp, build tools and configure probes are outside this retry. Keep raw
captures and logs outside Git. No replay, shard validation, license review
or publication is performed.

## Observed raw captures

The GMP capture contained 86 configure links and nine compile links.
Skip seven generators and libgmp.so.10.5.0. For libgmpxx.so.4.7.0,
all 12 direct objects (including cxx/.libs/dummy.o) reported GNU C++20
16.2.1 20260926 with `-g -O0`. The saved Portage environment still says
`-g -pipe -O2` for CXXFLAGS and adds `-std=gnu17` for CFLAGS. Keep this
evidence intact. A downstream gate that requires literal -O0 in those
environment fields will need separate review of the make override.

ppsldisc, ppstest, ppswatch and ppsctl each had one direct object with
GNU C23 16.2.1 20260926 and `-g -ggdb -O0`. The archive names were
gmp-6.3.0.tar.xz and pps-tools-1.0.3.tar.gz respectively.
