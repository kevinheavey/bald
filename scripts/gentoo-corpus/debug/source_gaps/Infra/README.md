# Infra release sources

Run with Python 3.11+, PyArrow and curl from the repository root. Choose a
trusted scratch cache and a new output directory outside Git. Allow 3 GiB.

```sh
d=scripts/gentoo-corpus/debug/source_gaps/Infra
python3 -B "$d/test_infra.py"
python3 -B "$d/infra.py" --cache /tmp/infra-cache --out /tmp/infra-stage
```

The resolver reads anonymous HTTPS indexes at
`kheavey/gentoo-linker-corpus@74401795299e7be1654b8dd0f72a8b41ab0f639e`.
It checks all 399 debug package tables and the source schema of
`gentoo-debug/recovery-20261230/w001/part-01`. From distinct root invocation
CPVs it removes successful debug builds with positive case counts, then
exact CPVs in sources.parquet at
`kheavey/gentoo-linker-corpus-sources@d816a027f196fc4fa25e17e3fa50815deac0e394`.

| Category | Invoked | Debug | Additional exact | Gap |
| --- | ---: | ---: | ---: | ---: |
| app-containers | 37 | 4 | 13 | 20 |
| app-metrics | 27 | 0 | 7 | 20 |
| dev-db | 70 | 33 | 26 | 11 |

The filename rules apply only to the reviewed release USE and non-live
recipes at Gentoo `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`. Review again
before changing pins. Most recipes rename to P.tar.gz. Include Go dependency
and vendor bundles, Cargo crates and the explicit native TLS snapshot.
SQLite doc and distrobuilder verify-sig are disabled. No ebuild runs.
The resolver screens release and literal recipe restrictions before
requesting archives. It stops fallback on HTTP 401, 403 or 451. It checks
size, BLAKE2B and SHA512 against each Manifest and SHA256 for indexed files.
A corrupt cache entry requires a fresh download.

Only complete CPVs enter the aggregate sources.parquet and per-CPV stage.
Each has the sources.py layout with bare archive names in build/distfiles,
sources.parquet, recipe.json and tree/ with the ebuild, Manifest, metadata
and package files. The recipe revision is the Gentoo commit. Configurations
are reconstructed locally. Shared eclasses, profiles and build overrides
remain external. This evidence establishes neither build success nor
redistribution rights.

Exit 0 means all staged. Inspect report.json for partial or missing archive
sets and restrictions. A fatal input error can leave no report.
