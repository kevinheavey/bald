# Stage Gentoo debug metadata

Use Python 3.11+ with pyarrow >=17. All inputs are local. From the repo root run

```sh
python3 scripts/gentoo-corpus/debug/review_metadata.py \
  --template part-01 --captures recaptured --review review.json \
  --tree tree.tgz --source-index release/sources.parquet \
  --distfiles distfiles --build campaign/build --out reviewed >metadata-files.json
```

Use a new output directory. A failed check returns 1 with diagnostics on stderr.
Keep stdout outside the shard. On success it maps attachment paths to SHA-256.
Inspect the 14 files before merging this map into approval.json's `files`.
Add separately reviewed LICENSES.md and notices and their hashes. This step
does not issue approvals, scan for host details, or verify links or replays.

The minimum private review input for one target and one installed owner is

```json
{
  "packages": {"app-text/tree-2.2.1": {"cp": "app-text/tree"}},
  "owners": ["app-text/tree-2.2.1", "sys-libs/glibc-2.43-r7"]
}
```

A pack approval with packages and owners maps works too. Include exactly the
reviewed target and base CPVs. Check installed restrictions separately where
base flags lack RESTRICT. Each target needs status, build.ns and effective.json
under `recaptured/category__package-version`. Only the public capture script's
flag fields are copied. Review their contents and ensure the selected scripts,
profile, runtime and Bald pins match the actual build. Supply the six actual
build scripts with --build if they differ from the template. The worker
regenerates build/packages and hashes the staged build files in provenance.

## Local inputs

* From [the pinned template](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/ccdc15369331c3f30017552b19ee2e2250848f6e/gentoo-debug/recovery-20261229-b/w001/part-01)
  retain SHA256SUMS, recipes.json, base-recipes.json, provenance.json,
  root-symlinks.json, tools/{LICENSE,fetch-case.py,replay.py} and
  build/{capture.sh,compile.sh,configure.sh,filter.py,prepare.py,run.sh}.
  No packs are needed. Use repeated `--recipes SHA256 PATH` and
  `--base-recipes SHA256 PATH` for other reviewed JSON arrays from that
  revision and the same tree and runtime. Use independent published file
  digests. Conflicting selected rows fail. Missing base rows need a pinned
  recipe including installed environment and ebuild hashes.
* Use the [Gentoo tree archive](https://codeload.github.com/gentoo/gentoo/tar.gz/57dec8dc002a965c647f8d7acd4ffb459e7a31fc)
  or an extracted tree with paths covered by the pinned recipe hashes.
  For targets without a debug recipe use the archive and add
  `--release-packages release/packages.parquet` from the dataset root.
  This requires a captured A archive list. Without it supply a pinned
  debug recipe. The worker never guesses the enabled archive subset.
* Use [sources.parquet](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394/sources.parquet)
  and place Gentoo mirror archives by basename in distfiles. Both Parquet
  indexes are checked against provenance when used. Only mirror sources
  need local archive bytes. Missing files block staging.

Run `python3 scripts/gentoo-corpus/debug/test_review_metadata.py` offline.
