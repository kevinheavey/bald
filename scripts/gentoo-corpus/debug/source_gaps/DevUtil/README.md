# Stage dev-util source gaps

Run from the repository root with Python 3.11+, PyArrow and curl. Use a
trusted cache and a fresh output directory outside Git with 5 GiB free.

```sh
d=scripts/gentoo-corpus/debug/source_gaps/DevUtil
python3 -B "$d/test_devutil.py"
python3 -B "$d/resolve.py" --cache /tmp/duc --out /tmp/devutil-stage
```

The release invocations at kheavey/gentoo-linker-corpus revision
74401795299e7be1654b8dd0f72a8b41ab0f639e contain 254 distinct dev-util
CPVs, including probes. Across 399 debug package tables, 116 had build_ok,
zero bfd_exit and positive cases. This keeps re2c-3.1 (zero cases) in scope.
Exact sources.parquet rows at kheavey/gentoo-linker-corpus-sources revision
d816a027f196fc4fa25e17e3fa50815deac0e394 remove another 76, including
kernelshark-2.4.0-r1 (timed out). The remaining 62 recipes select 822
CPV/file pairs with 672 distinct names.

Selection is specific to Gentoo 57dec8dc002a965c647f8d7acd4ffb459e7a31fc
and the release USE flags. Review it again if changing the pins. The Haskell
helper supplies the unchanged index and tree digests and reads recipe files
from the checked snapshot. The resolver checks the debug tables together by
ordered path and SHA-256. It reads literal Cargo lists and renamed archives,
includes libabigail's prebuilt docs and excludes HIP tests. It never executes
ebuilds or unpacks distfiles.

The Libraries helper screens release and literal recipe restrictions
(fetch, mirror, bindist) before archive requests. Indexed basenames suggest
candidates from the source release, followed by public Gentoo mirrors.
Acceptance requires Manifest size, BLAKE2B and SHA512, plus indexed size
and SHA-256 when available. HTTP 401, 403 or 451 stops fallback. Remove
corrupt cache entries before retrying. Static checks cannot establish
redistribution rights.

Only complete CPVs enter OUT/sources.parquet. Each OUT/dev-util/package-version
also contains tree/, build/distfiles/, recipe.json and sources.parquet.
Bare names and six columns follow sources.py and the pilot at
gentoo-debug/recovery-20261230/w001/part-01. Reconstructed configurations
use tree-relative ebuild paths and the Gentoo revision. Shared eclasses,
profiles and debug overrides remain external. Staging does not test builds.

Inspect OUT/report.json for staged, partial, missing and restricted CPVs,
including per-file errors. Incomplete coverage exits nonzero. An invalid
index, tree or Manifest stops the run before archive downloads.
