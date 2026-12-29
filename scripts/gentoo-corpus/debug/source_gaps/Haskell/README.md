# Recover the dev-haskell source gap

Run from the repository root with Python 3.11+ and PyArrow. Use a trusted
cache outside Git and a new output directory. The first run downloads public
metadata, the pinned Gentoo tree and selected distfiles anonymously.

```sh
dir=scripts/gentoo-corpus/debug/source_gaps/Haskell
python3 -B "$dir/test_haskell.py"
python3 "$dir/resolve.py" --cache /tmp/hgap --out /tmp/hgap/staged
```

The resolver pins both Hugging Face revisions in the code. It verifies the
root indexes, the Gentoo snapshot and a combined digest over the sorted paths
and SHA-256 values of all 398 debug package tables. For this revision,
the release invocation table contains 585 distinct dev-haskell CPVs.
Successful debug packages (build_ok, zero bfd_exit and positive cases)
remove 276. Exact CPVs in the release sources table remove another 9.

The remaining 300 CPVs all staged from distfiles.gentoo.org. The 376 rows
have 374 distinct SHA-256 values. Three Cabal recipes use the same snapshot.
None of the hashes were in the release source index. The resolver checks
indexed basenames first, then Gentoo and the recipe upstream. Every candidate
must match the selected Manifest size, BLAKE2B and SHA512. Indexed candidates
also require the indexed SHA-256 and size.

Selection is specific to the pinned ebuilds and haskell-cabal.eclass.
It uses the release USE flags, including disabled doc for alex, and handles
76 separate Cabal revisions. It never executes recipes. The restriction
screen uses the release metadata and literal recipe restrictions. No gap
recipe had a fetch, mirror or bindist restriction.

Each complete CPV gets tree/, build/distfiles/, recipe.json and sources.parquet
under OUT/category/package-version. The layout and six source columns follow
Gentoo29Source at c177c31531f186333ab6e3cf74210fbf1e4e1ebb and public shard
gentoo-debug/recovery-20261229-b/w001/part-01. The configuration records
describe the release package, with tree-relative ebuild paths and bare
distfile names. They do not assert a new debug capture or redistribution rights.

OUT/report.json distinguishes staged, missing, partial (some archives verified)
and restricted (including HTTP 401, 403 or 451). Only staged CPVs have output
directories. Exit status is nonzero for incomplete coverage or invalid inputs.
Cached files are rechecked. Remove a corrupt cache entry before retrying.
