# Recover dev-python source rows

From the repository root with Python 3.11+, PyArrow and curl, use a trusted
scratch cache and a new output directory outside Git.

```sh
dir=scripts/gentoo-corpus/debug/source_gaps/Python
python3 -B "$dir/test_python_gap.py"
python3 -B "$dir/resolve.py" --cache /tmp/pygap --out /tmp/python29
```

The script reads anonymous public data at the revisions in `python_gap.py`.
At corpus commit `ccdc15369331c3f30017552b19ee2e2250848f6e`, 251 distinct
dev-python CPVs have root invocation rows. Across 398 gentoo-debug package
tables, 142 of those succeeded with positive case counts. Of the remaining
109, 37 have exact sources.parquet rows at source release
`d816a027f196fc4fa25e17e3fa50815deac0e394`. All 72 gaps staged in the
reference run. Of 575 distinct files, 393 came from that release and 182
from Gentoo distfiles, yielding 935 CPV/file pairs.

The selection is specific to these release USE flags and the reviewed
recipes at Gentoo `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`. An aggregate
digest pins all 72 ebuilds, 72 Manifests and 21 referenced patches before
archive downloads. The mapping covers normalized PyPI names, recipe renames,
extra archives and literal Cargo lists. Test and provenance inputs are
disabled. No ebuild runs. A shared filename only identifies a candidate.
The resolver verifies size, BLAKE2B and SHA-512 against each target Manifest
and SHA-256 for indexed downloads. Crates.io is a final fallback for crates.

Only complete CPVs get a tree, build/distfiles, recipe.json and the six
sources.parquet columns from recovery-20261229-b/w001/part-01. As in
Gentoo29Source `c177c31531f186333ab6e3cf74210fbf1e4e1ebb`, names in the
archive rows are bare. Here the recipe revision identifies the Gentoo
commit and configuration files are bare distfile names. These reconstructed
configurations are local evidence, separate from the release index. They
omit shared eclasses, profiles and campaign overrides.

Exit 0 means all staged. Inspect report.json for missing (no verified files),
partial (some verified) or restricted (skipped before archive fetch).
Metadata or recipe integrity failures abort the run. Use a fresh cache to
retry corrupt cached files. The restriction check is specific to this pinned
review and does not grant redistribution rights.
