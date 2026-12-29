# Offline debug attachment review

Use Python 3.11+ with PyArrow 17+ from the checkout root.

```sh
dir=scripts/gentoo-corpus/debug
python3 "$dir/attachment_review.py" --metadata staged --review reviewed.json \
  --source-index release/sources.parquet --distfiles local-distfiles
python3 "$dir/attachment_review.py" --metadata part-01 --pilot \
  --source-index release/sources.parquet
ATTACHMENT_PILOT=part-01 ATTACHMENT_INDEX=release/sources.parquet \
  python3 -B "$dir/test_attachment_review.py" -v
```

For staging, merge the metadata and notice outputs in a fresh directory.
Supply the independently reviewed relative path to lowercase SHA-256 map
as JSON outside it, either directly or under `files`. Optional `owners`
beside `files` uses the packer format for license and notice references.
No decision fields are needed or evaluated. Keep the inputs immutable.
Include all attachments and no unrelated files. Supply bare local filenames
under --distfiles for bucketed Gentoo mirror URLs. Hosted archive references
use the SHA-256 pinned sources.parquet from
`kheavey/gentoo-linker-corpus-sources@d816a027f196fc4fa25e17e3fa50815deac0e394`.

For the public test use `kheavey/gentoo-linker-corpus` revision
`74401795299e7be1654b8dd0f72a8b41ab0f639e`, directory
`gentoo-debug/recovery-20261230/w001/part-01`. Copy SHA256SUMS,
sources.parquet, the four root JSON attachments listed in REQUIRED,
LICENSES.md, build/, tools/ and notices/. No data pack is needed.
Pilot mode derives the file map from the pinned manifest and compares
the published source rows. The original provenance lacks build_sha256,
so the canonical sorted JSON build map digest is pinned separately.
New stages must include build_sha256. The provenance pin covers the
pilot JSON serialized with Python json.dumps(sort_keys=True) after
removing flags, template_revision and build_sha256.

Exit zero prints counts. A mismatch stops at the first error with exit 1.
This checks literal rebuild references for the pilot layout without
executing scripts or resolving dynamic paths. The reviewed map is trusted.
Hosted archives are checked against index records, not downloaded.
Tree and installed recipe hashes receive syntax checks only. No extraction,
rebuild, replay, host scanning, legal clearance or publication is performed.
