# System source recovery

Run from the repository root with Python 3.11+, PyArrow and curl. Allow
about 3 GiB for a trusted scratch cache and one fresh output outside Git.

```sh
d=scripts/gentoo-corpus/debug/source_gaps/SystemSources
export SYSTEM_SOURCES_CACHE=/tmp/system-cache SYSTEM_SOURCES_OUT=/tmp/system-out
python3 -B "$d/resolve.py" --cache "$SYSTEM_SOURCES_CACHE" --out "$SYSTEM_SOURCES_OUT"
python3 -B "$d/test_system_sources.py" -v
```

Without the environment variables the tests run offline and skip the real
output audit. The resolver rechecks cached files. Remove any corrupt cache
entry before retrying with a new output directory.

## Pinned gap

At kheavey/gentoo-linker-corpus 74401795299e7be1654b8dd0f72a8b41ab0f639e,
435 distinct release invocation CPVs in sys-cluster, sys-apps, sys-fs and
sys-libs include probe-only cases. Subtract 331 successful debug CPVs
(build_ok, bfd_exit zero and positive cases across 399 package tables).
An independent union of exit-zero CPVs across the 399 debug invocation
tables gave the same gap. At kheavey/gentoo-linker-corpus-sources
d816a027f196fc4fa25e17e3fa50815deac0e394, sources.parquet covers 73 more.
The remaining 31 include sys-libs/libudev-compat-186-r1, already configured
with zero distfiles. Its ebuild takes udev_old.c from files/ and its hash
matches configurations.parquet. It needs no archive row.

The first column of archives.txt lists the 30 remaining exact CPVs.
The other columns give the reviewed release SRC_URI filenames including
renames, patches, the fd secondary archive, Go dependencies and uutils
bundles. The resolver adds individual crates from the pinned literal CRATES
lists for fd, ripgrep and zram-generator. timezone-data has verify-sig off.
Recheck these decisions if changing any pin. The Haskell resolver supplies
the snapshot reader and unchanged input hashes. The Gentoo snapshot at
57dec8dc002a965c647f8d7acd4ffb459e7a31fc is SHA-256 checked before reading.

## Evidence

The Libraries resolver screens release restrictions and literal RESTRICT
assignments for fetch, mirror and bindist. It stops fallback on HTTP 401,
403 or 451. Anonymous HTTPS downloads require Manifest size, BLAKE2B
and SHA512 and, for shared indexed filenames, the indexed SHA-256 too.
The 233 expected rows use 219 distinct files (1,299,039,670 bytes).
No ebuild runs and no downloaded distfile is unpacked.

report.json records each CPV and per-file results. Missing, partial and
restricted sets produce no source rows and a nonzero exit. Complete sets
get tree/ with the ebuild, Manifest, metadata and files/ where present,
build/distfiles/, recipe.json and sources.parquet. The combined table
uses the six columns and bare filenames of
gentoo-debug/recovery-20261230/w001/part-01. Configurations reconstruct
release USE and file requirements. Shared eclasses, profiles and build
overrides remain external. Static review establishes neither build success
nor redistribution rights.
