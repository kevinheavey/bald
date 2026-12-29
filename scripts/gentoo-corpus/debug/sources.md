# Stage exact Gentoo sources

From the repository root with Python 3.11+ and PyArrow installed, use a trusted
local cache and a fresh output directory outside Git.

```sh
worker=scripts/gentoo-corpus/debug/sources.py
python3 "$worker" --cache /tmp/gentoo-cache --out /tmp/tree-stage app-text/tree-2.2.1
python3 "$worker" --offline --cache /tmp/gentoo-cache --out /tmp/tree-again app-text/tree-2.2.1
python3 -B scripts/gentoo-corpus/debug/test_sources.py
```

Pass multiple exact CPVs separated by spaces. The default stages the union of
their indexed archives per CPV and retains each configuration separately.
For one CPV, add `--use 'abi_x86_64 amd64 elibc_glibc kernel_linux'` to require
that exact enabled flag set. An empty archive list is valid.

The worker pins the SHA256SUMS digest from
`kheavey/gentoo-linker-corpus-sources@d816a027f196fc4fa25e17e3fa50815deac0e394`.
The cache mirrors release paths under the revision. Every read checks SHA-256,
including both Parquet indexes. Ebuild hashes must agree with configurations,
and archive paths must match on both CPV and file in sources, with matching
size and digest. Remove a corrupt cache file before retrying online.
Only anonymous release downloads are used. No archive extraction, shell
evaluation, package execution or fallback to another source occurs.

Stdout (JSON lines) and `OUT/report.json` (array) give one result per distinct
request. Exit 0 means all staged, 1 means at least one failure, 2 means CLI
usage error. Missing inputs and integrity failures are `unavailable`.
HTTP 401/403/451 and literal fetch, mirror or bindist in simple RESTRICT
assignments are `restricted`. The screen may flag inactive branches and miss
dynamic or inherited restrictions. It does not determine redistribution rights.

Each successful `OUT/category/package-version/` contains

- `tree/` with the exact ebuild, Manifest, indexed files/ and metadata.xml if present
- `build/distfiles/` with bare archive names
- `sources.parquet` with cpv, file, url, sha256, size and license
- `recipe.json` with release configurations, recipe hashes relative to tree/
  and archive records

The archive layout and columns follow `gentoo-debug/recovery-20261229-b/w001/part-01`
at `kheavey/gentoo-linker-corpus@ccdc15369331c3f30017552b19ee2e2250848f6e`,
using pinned release URLs. The recipe is source evidence only. It omits
capture-time settings, shared eclasses, profiles and variant overrides.
Debug packages absent from the release remain unavailable.
