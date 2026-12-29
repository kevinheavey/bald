# BuildSources recovery

Run from the repository root with Python 3.11+, PyArrow and curl. Use a trusted
scratch cache and a new output directory outside Git. Allow 3 GiB.

```sh
d=scripts/gentoo-corpus/debug/source_gaps/BuildSources
python3 -B "$d/resolve.py" --cache /tmp/build-cache --out /tmp/build-sources
BUILD_SOURCES_OUT=/tmp/build-sources python3 -B "$d/test_build_sources.py"
```

The resolver reads anonymous public inputs from
`kheavey/gentoo-linker-corpus@74401795299e7be1654b8dd0f72a8b41ab0f639e`.
It checks the release invocation and package indexes and a SHA-256 over all
399 debug invocation paths in string order and their binary SHA-256 digests.
The six source columns match the pilot at
`gentoo-debug/recovery-20261230/w001/part-01`.

There are 459 distinct release invocation CPVs in scope, including probes.
Subtracting 323 CPVs with at least one zero-exit debug invocation and 99
more exact CPVs from `sources.parquet` at
`kheavey/gentoo-linker-corpus-sources@d816a027f196fc4fa25e17e3fa50815deac0e394`
leaves the 37 CPVs in [archives.txt](archives.txt).

| Category | CPVs | Source rows |
| --- | ---: | ---: |
| dev-build | 5 | 8 |
| dev-java | 8 | 10 |
| dev-perl | 9 | 9 |
| dev-scheme | 4 | 4 |
| dev-tcltk | 6 | 8 |
| dev-vcs | 5 | 8 |

The mapping records the complete archive selection for each reviewed ebuild
at Gentoo `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`. The Haskell resolver's
snapshot digest pins the recipe bytes. Review the mapping again if inputs
change. It accounts for Perl DIST_VERSION, SRC_URI renames, Jansi headers,
Bazelisk's 1.29.0 dependencies and Racket's non-minimal build. The release
has test and verify-sig disabled. Itk and Thread share tclconfig, so 47
rows require 46 distinct downloads.

The Libraries resolver checks release restrictions and literal RESTRICT
assignments before archive requests. It stops on HTTP 401, 403 or 451.
Each file must match Manifest size, BLAKE2B and SHA512, plus indexed SHA256
where available. No ebuild runs and no distfile is unpacked. Static review
does not establish redistribution rights.

Inspect report.json for resolved, restricted, partial or missing CPVs.
Only complete sets enter sources.parquet and receive per-CPV sources.parquet,
build/distfiles, tree and recipe.json. Exit 1 indicates unresolved CPVs or
a fatal error. Without a completed report, discard the output. The tree
contains the exact ebuild, Manifest, metadata.xml when present and files/.
Use the pinned Gentoo tree for shared eclasses and profiles. The reconstructed
release configurations do not establish debug build success.
