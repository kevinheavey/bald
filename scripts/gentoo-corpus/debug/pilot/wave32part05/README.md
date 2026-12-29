# Wave 32 part 05 private target evidence

Use Python 3.11+ and curl from the repository root. Keep both directories
private and outside Git. Omit --fetch to reuse the cache with a fresh output.

```sh
p=scripts/gentoo-corpus/debug/pilot/wave32part05
work=$(mktemp -d)
python3 -B "$p/extract05.py" --fetch "$work/cache" "$work/review"
WAVE32_05_CACHE="$work/cache" python3 -B "$p/test_wave32part05.py" -v
```

The first five fields in each target come from sources.parquet in
kheavey/gentoo-linker-corpus-sources at d816a027f196fc4fa25e17e3fa50815deac0e394
(SHA-256 ced4198fb5053b630111b723e75ce6d7ec3384feeafb0659679c056392441e79).
Pilot 3 supplies the loader and source URL. Verify size and SHA-256 before
reading the tar. Each members_sha256 pins the SHA-256 of Python's default
json.dumps(mapping, sort_keys=True).encode() where mapping associates each
root-relative regular filename with its lowercase full-byte SHA-256.
Generic texts come from the pinned SHA256SUMS of kheavey/gentoo-linker-corpus
74401795299e7be1654b8dd0f72a8b41ab0f639e, gentoo-debug/recovery-20261230/w001/part-01.
Supply them as local texts because review_notices.py pins an earlier public part.

Read targets.json exceptions and private members.json alongside owners.json.
Whole documents and one-based inclusive lines supplement a heuristic comment
scan. The extractor also scans build files containing "special exception".
Keep build tool terms separate from any target linking exception. Ranges are
zero-based byte offsets with exclusive end and excerpt SHA-256. Identical
bytes share the first upstream path within a CPV. Follow the digest back
to every occurrence before attributing an exception. The reviewer displays
only basenames. exception_in_selection checks literal phrase counts only.

The pinned run mapped 1,702 of 2,754 regular files to excerpts or documents.
390 scanned files had no selection and 662 were outside the scan. Among
selected files the heuristic flagged 66 attribution-only entries and three
external LICENSE references. Check all paths against actual inputs, including
unflagged excerpts, generated files, bundled alternatives and Gentoo patches.
A keyword match cannot establish complete terms or provenance.

After matching archives and effective LICENSE, merge needed owners under
owners with separate capture and base evidence. Preserve wave32part05 under
the reviewer's --sources root. Obtain RESTRICT from actual build evidence.
The test uses index licenses and expects unknown RESTRICT and no selected
records for each CPV. No builds, approvals or publication are implied.
