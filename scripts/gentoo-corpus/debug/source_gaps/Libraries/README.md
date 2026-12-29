# Library source gaps

Run from the repository root with Python 3.11+, PyArrow and curl. Use a
trusted cache and a fresh output directory outside Git. Allow about 4 GiB.

```sh
dir=scripts/gentoo-corpus/debug/source_gaps/Libraries
python3 -B "$dir/test_libraries.py"
python3 -B "$dir/resolve.py" --cache /tmp/libdata --out /tmp/libraries-out
```

The resolver uses anonymous HTTPS. It checks the two release indexes and
the ordered digest of all 398 debug package tables at
`kheavey/gentoo-linker-corpus@ccdc15369331c3f30017552b19ee2e2250848f6e`.
It takes distinct root invocation CPVs in dev-cpp, dev-libs and sci-libs
(including failed package builds), subtracts debug packages with build_ok
true, then subtracts exact CPVs in sources.parquet at
`kheavey/gentoo-linker-corpus-sources@d816a027f196fc4fa25e17e3fa50815deac0e394`.
That leaves 184 CPVs from 880, after removing 565 and 131 respectively.

## How the mapping was reviewed

The gap, release USE and a digest over the ordered ebuild and Manifest pairs
pin this mapping to Gentoo 57dec8dc002a965c647f8d7acd4ffb459e7a31fc.
Read SRC_URI statically, including renames and unconditional patch and data
downloads. In this set test, benchmark and verify-sig are disabled. The
common case is `${P}.tar.gz` (strip the Gentoo revision). archives.txt
overrides that rule with the entire list for each exceptional CPV. For
example, clog takes a cpuinfo snapshot and Criterion requires four archives.
Re-review the list and flags before changing any pins. No shell evaluation
or extraction is involved.

The resolver screens release restrictions and literal recipe assignments
for fetch, mirror and bindist. HTTP 401, 403 and 451 stop fallback for that
file. This static check cannot determine redistribution rights. A shared
indexed filename still requires the target Manifest size, BLAKE2B and
SHA512, plus the indexed SHA256. Other files use Gentoo mirrors and the
same Manifest checks. Delete corrupt cache entries before retrying.

## Outputs

report.json lists every CPV. Missing means no verified files, partial means
some verified files, restricted means access or policy prevented recovery.
Only complete sets enter sources.parquet. Exit 1 indicates unresolved CPVs
or a fatal error. Check for a finished report before consuming results.

The six source columns and bare filenames follow
`gentoo-debug/recovery-20261229-b/w001/part-01`. Per-CPV directories also
contain sources.parquet, build/distfiles, tree with ebuild and Manifest,
and recipe.json with the release flags and hashes. This matches the source
row and distfile layout of Gentoo29Source at
c177c31531f186333ab6e3cf74210fbf1e4e1ebb. Use the pinned Gentoo checkout
for files/, eclasses and profiles. These are supplementary source rows,
not full build roots or evidence of successful debug captures.
