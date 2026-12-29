# Recover Apps sources locally

From the repository root use Python 3.11+, PyArrow and curl. Choose a trusted
scratch cache and a fresh output directory outside Git. Allow 4 GiB.

```sh
d=scripts/gentoo-corpus/debug/source_gaps/Apps
python3 -B "$d/test_apps.py"
python3 -B "$d/resolve.py" --cache /tmp/apps-cache --out /tmp/apps-stage
```

The resolver checks the root release indexes and the sorted path and SHA-256
pairs of 399 debug package tables from kheavey/gentoo-linker-corpus at
`74401795299e7be1654b8dd0f72a8b41ab0f639e`. Count distinct root invocation
CPVs, including probes. Remove successful debug CPVs (build_ok, zero bfd_exit,
positive cases), then remaining exact CPVs in sources.parquet from
kheavey/gentoo-linker-corpus-sources at
`d816a027f196fc4fa25e17e3fa50815deac0e394`.

| Category | Release | Debug | Exact sources removed | Gap |
| --- | ---: | ---: | ---: | ---: |
| app-misc | 217 | 153 | 47 | 17 |
| app-text | 207 | 144 | 53 | 10 |
| app-admin | 109 | 2 | 78 | 29 |

The Haskell helper supplies the pinned Gentoo snapshot and recipe reader.
The mapping was reviewed against SRC_URI at
`57dec8dc002a965c647f8d7acd4ffb459e7a31fc` and the release USE flags.
Re-review before changing pins. Test and verify-sig are disabled. jpipe uses
the Go bundle. Cargo recipes use their literal crate lists. Only xtail,
oneko and fbpdf use every DIST entry. manpager builds from files/manpager.c
in the verified snapshot, with no Manifest or distfiles. Its stage has a
typed empty source table and contributes no archive row.

The Libraries helper screens release and literal recipe restrictions, tries
shared indexed filenames and public Gentoo mirrors, and checks size, BLAKE2B
and SHA512 against the target Manifest plus SHA-256 for indexed files.
Access denials stop fallback. No recipe or archive is executed. Remove
corrupt cached downloads before retrying. The static restriction screen
does not establish redistribution rights.

Inspect report.json for staged, restricted, missing or partial results.
Only complete sets enter the aggregate sources.parquet and per-CPV stages.
An unresolved CPV or fatal input error gives a nonzero exit. Require a
finished report. The six columns and bare names follow
`gentoo-debug/recovery-20261230/w001/part-01`. As in sources.py, each stage
contains tree/, build/distfiles/, recipe.json and sources.parquet. The recipe
revision is Gentoo's tree commit. Configurations reconstruct release USE and
local filenames. Shared eclasses, profiles and capture overrides remain
external. Staging does not show that a debug build succeeded.
