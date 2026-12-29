# Recover media-libs and media-gfx sources

Use Python 3.11+, PyArrow and curl. Run from the repository root with a
trusted cache and fresh output directory outside Git. Allow 3 GiB of space.

```sh
d=scripts/gentoo-corpus/debug/source_gaps/Media
python3 -B "$d/test_media.py"
python3 -B "$d/resolve.py" --cache /tmp/media-cache --out /tmp/media-stage
```

At kheavey/gentoo-linker-corpus revision
74401795299e7be1654b8dd0f72a8b41ab0f639e, take distinct CPVs from root
invocations, including probes. Subtract successful debug packages across
399 tables (build_ok, zero bfd_exit and positive cases), then exact CPVs
in kheavey/gentoo-linker-corpus-sources at
d816a027f196fc4fa25e17e3fa50815deac0e394.

| Category | Release | Debug | Additional exact | Gap |
| --- | ---: | ---: | ---: | ---: |
| media-libs | 414 | 340 | 37 | 37 |
| media-gfx | 175 | 82 | 80 | 13 |

The resolver checks the ordered debug table hashes and reuses the Haskell
worker's unchanged root index and Gentoo snapshot hashes. Selection is
reviewed for release USE and Gentoo 57dec8dc002a965c647f8d7acd4ffb459e7a31fc
only. Recheck SRC_URI before changing pins. It includes unconditional
patches, data and vendor archives, and reads literal CRATES and NUGETS.
Test, signature, OpenCV contrib and Mesa Rust downloads are disabled here.
No ebuild or downloaded code runs.

The Libraries worker screens release and literal recipe restrictions,
stops on HTTP 401/403/451 and checks Manifest size, BLAKE2B and SHA512.
Indexed names also require matching size and SHA-256. Clear corrupt cache
entries before retrying. This static review cannot grant redistribution rights.

OUT/report.json gives per-CPV results. Missing, partial and restricted
CPVs cause nonzero exit and receive no rows. Complete sets go into
OUT/sources.parquet and OUT/category/package-version/ with tree/,
build/distfiles/, recipe.json and sources.parquet. Bare names and the
six columns match gentoo-debug/recovery-20261230/w001/part-01 and
sources.py. The configuration records release USE and local filenames.
The recipe revision identifies the Gentoo tree. Shared profiles, eclasses
and campaign overrides remain external. Staging does not imply build success.
