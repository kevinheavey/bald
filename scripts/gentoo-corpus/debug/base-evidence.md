# Installed evidence for Gentoo debug captures

Use Python 3.11+ and pyarrow >=17. Work offline with a fresh private
output directory. From the checkout root run

```sh
python3 scripts/gentoo-corpus/debug/base_evidence.py \
  --public-part part-01 --base-tar base.tar \
  --source-index release/sources.parquet --distfiles dist --out base-stage
```

Repeat `--owner CATEGORY/PF` for a subset. The default stages all six
published installed packages and sys-devel/binutils-2.47. This is a reusable
pool. Select only actual input owners for each shard. Reference linker use
alone does not make binutils a case input.

* Keep SHA256SUMS, provenance.json, base-recipes.json and the relevant
  generic and upstream notices from
  [part-01](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/ccdc15369331c3f30017552b19ee2e2250848f6e/gentoo-debug/recovery-20261229-b/w001/part-01).
  Follow its README to obtain the uncompressed base.tar. No extraction needed.
* Use the [release index](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394/sources.parquet).
  Supply every selected archive by basename under dist, including patches.
  Use the URLs in base-recipes.json plus distfiles/5e/binutils-2.47.tar.xz
  and distfiles/0c/binutils-2.47-patches-1.tar.xz at that source revision.
  The full pool uses 94 files. The additional GCC validate-failures script
  in the release index is absent from the installed A list.
* The checker compares the installed ebuild and environment hashes, flags
  and archive selection to the published rows. It derives the missing
  binutils row from the pinned installed records and source index and checks
  the reference linker digest and CONTENTS entry. It reads saved declarations
  without evaluating shell code. RESTRICT is empty in the saved environments
  for zlib and gcc-config. For ncurses the installed value repeats test.
* The printed SHA-256 covers base-stage/base-recipes.json. After inspection
  pass both to review_metadata.py with `--base-recipes SHA256 PATH`. Its
  review input must separately identify the selected targets and owners.
  For review_notices.py merge just the needed entries from base-evidence.json's
  owners into the private evidence alongside independent target and capture
  records. Use Metadata's filtered base recipes. Make the upstream and notices
  directories available under --sources, retaining relative paths and hashes.
  Never copy the private stage wholesale into a shard. Discard partial output
  on failure.

The glibc COPYING.LIB link resolves to COPYING.LESSERv2. Both published
texts, LICENSES, zlib LICENSE and GCC COPYING.RUNTIME match source bytes.
The ncurses COPYING difference matches the two hunks in the 20250104 patch.
This comparison does not replay the full patch series. Source headers are
selected examples. Review attribution completeness, generated configuration,
source obligations and each input independently. Check GCC runtime eligibility
per file, including the older generic libgcc and libstdc++ terms. The LTO plugin
has a separate GPL header. No target notices or approvals are generated.

Run `python3 scripts/gentoo-corpus/debug/test_base_evidence.py`. For the
integration test set BASE_EVIDENCE_FIXTURE to the part directory with
base.tar, dist/ and the release sources.parquet alongside it (use a scratch
copy to avoid replacing the shard's own sources.parquet). Put the debug
directories of Gentoo29Notices 1a898be2fc61bfbd59a95183ca2f73542eb6def7
and Gentoo29Metadata 076b71da63e86a608f286a400c79a169b05dddf7 on PYTHONPATH.
The test uses an intentionally incomplete dummy target and checks only the
installed side of both review tools.
