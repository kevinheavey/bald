# Recover dev-ml distfiles

Use Python 3.11 or later with PyArrow and curl. Run from the repository root.
Choose fresh scratch directories outside Git. Reuse the inputs directory for
later resolver runs.

```sh
d=scripts/gentoo-corpus/debug/source_gaps/OCaml
python3 -B "$d/fetch_inputs.py" /tmp/ocfresh
python3 -B "$d/resolve.py" --inputs /tmp/ocfresh --out /tmp/ocfinal
python3 -B "$d/test_ocaml.py"
```

The helper downloads public indexes and the Gentoo snapshot. An existing input
directory can also supply these files directly.

* At the root, use invocations.parquet, packages.parquet and all 398
  gentoo-debug/**/invocations.parquet files from kheavey/gentoo-linker-corpus
  at ccdc15369331c3f30017552b19ee2e2250848f6e.
* Put sources.parquet from kheavey/gentoo-linker-corpus-sources at
  d816a027f196fc4fa25e17e3fa50815deac0e394 under src/.
* Keep dev-ml/ and eclass/llvm.org.eclass from Gentoo
  57dec8dc002a965c647f8d7acd4ffb459e7a31fc at the root.

The resolver checks pinned hashes including the sorted relative paths and
binary SHA-256 digests for the debug shards and selected recipes. It accepts
only this snapshot. The 233 distinct release invocation CPVs include probes.
Subtract 50 debug CPVs with exit zero, including w027 rows with null replay
status, then 44 additional exact source CPVs. This leaves 139 packages.

Each audited recipe requires one distfile. The resolver reads literal release
SRC_URI assignments, including renames, and handles LLVM's inherited tarball
with verify-sig disabled in the release USE set. It checks restrictions before
archive requests. An indexed basename and size can suggest an archive.
Acceptance requires the indexed SHA-256 when applicable and both Manifest
digests plus size for every download. The public Gentoo mirror precedes the
upstream HTTPS fallback. No ebuild or archive contents are executed.

The per-CPV tree, build/distfiles, recipe.json, sources.parquet and report.json
layout follows Gentoo29Source c177c31531f186333ab6e3cf74210fbf1e4e1ebb
and the six source columns in gentoo-debug/recovery-20261229-b/w001/part-01.
The revision identifies the Gentoo tree. Configurations describe the release
USE and local archive names. They are reconstructed evidence, not original
source-index records. Shared eclasses, profiles and capture overrides remain
external. This does not establish build success or redistribution rights.

Exit zero means all staged. In report.json, partial indicates incomplete recipe
or Manifest evidence, missing indicates no verified download, and restricted
indicates a restriction or access refusal. Only staged CPVs receive rows.
A changed index or recipe set aborts the run before archive resolution.
