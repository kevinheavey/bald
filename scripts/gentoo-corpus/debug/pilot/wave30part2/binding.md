# Bind wave 30 part 2 notices to private links

Run from the Bald root with Python 3.11+, PyArrow 17+ and zstandard 0.22+.
Keep captures, selections, excerpts, diagnostics and all output in private
scratch outside Git. Use a completed, immutable batch. The binder works
offline and never executes captured commands.

## Prepare the notice sources

Use the [committed extractor](README.md). Only the optional cache fill needs
anonymous HTTPS access. Skip it if the verified cache is already available.

```sh
set -eu
umask 077
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave30part2
w=$(mktemp -d)
python3 -B "$p/extract_wave30part2.py" --fetch "$w/cache" "$w/seed"
```

With the populated cache, run offline into a fresh directory.

```sh
python3 -B "$p/extract_wave30part2.py" "$w/cache" "$w/extracted"
```

Pass `"$w/extracted"` as `--work`. Its original `evidence.json` must hash to
`55efa577a17ba706d89d82c0f613df525208a6273415a21125f5c009e735c571`.
This pins all eleven CPVs, the archive and Gentoo file hashes, member
ranges, attribution notes and text references. Leave `sources/wave30part2/`
in place. The notice reviewer rehashes every selected excerpt and license.

## Bind a selection offline

Use the original [ownership draft](../../review-owners.md) and a UTF-8 CSV.
When generating a new draft, pass the dataset root `objects.parquet` from
the test instructions below to `--release-objects`. Set `batch` to the local
batch root. A typical layout is

```text
draft.json
candidates.csv
recaptured/<category>__<pf>/
  effective.json
  records/installed.json
  records/links-bfd/<record>.json
  status                    optional
  archives                  optional
```

Use the exact header below. Copy each desired row from
`packages[cpv].candidates[capture_sha256]` in the draft. The digest is
the 64-digit lowercase SHA-256 of the original record bytes. Preserve the
exact CPV including revision, the 24-digit lowercase hex case ID, the JSON
basename including `.json` and the output spelling. Quote commas as CSV.

```csv
cpv,case_id,capture_sha256,record,output
```

Select one or more links in this part. Select each case ID, digest and
per-package basename only once. A repeated case ID can have different raw
digests. Other CPVs are counted and skipped without needing their capture
directories. Keep the new destination outside both input trees.

```sh
status=0
python3 -B "$p/bind_captures.py" --captures "$batch/recaptured" \
  --draft "$batch/draft.json" --candidates "$batch/candidates.csv" \
  --work "$w/extracted" --out "$w/bound" || status=$?
test "$status" -le 1
python3 -m json.tool "$w/bound/gaps.json"
```

* **Exit 2** rejects invalid input, a used destination or a staging failure.
* **Exit 1** writes a private draft with issues. `shared_owners` need
  independent upstream notices and license texts. `unknown_restrict` lists
  owners with no captured RESTRICT. `uncovered` groups affected paths by
  owner as `[target, capture_sha256, inputs or response_files, path]`.
* **Exit 0** means mechanical notice checks passed. Review `warnings` even
  then, including source exceptions, generator hints and response files.

The binder compares the installed and effective hashes with the draft,
checks the installed target and reconstructs each selected candidate from
the original GNU ld record, including the input and response-file owners.
It rejects probes, failed or incomplete links, conflicting or unresolved
owners, links without a target-owned input and reviewed selections. The
whole-draft checksum includes every installed inventory. `snapshot_checked`
is false for a subset. Each selected candidate and its owner observations
are still checked. `unselected_targets` lists the other CPVs in this part.

Effective LICENSE must match the pinned source. Captured A and USE must
match the archive basename and a pinned source configuration when present.
Missing A or USE produces a warning. If supplied, status must be zero,
each compile archives line must agree and a nonempty installed distfile
list must match. An installed target can predate the compile. Its terms
are checked separately and cannot fill a missing effective RESTRICT.
An absent RESTRICT stays absent in evidence and recipes. An explicit empty
string stays empty. Null, conflicting values, `fetch`, `mirror` and `bindist`
fail binding. Resolve inconsistent shared metadata before combining builds.

`evidence.json` retains the selected archive provenance, owner suggestions,
record identities and hashes of the draft, CSV, extraction and metadata.
`packages[cpv].approved` is the [notice reader](../../review-notices.md)
selection field only. No roles or approvals are granted. Every owner has
`redistributable: false`. The recipe arrays project just the fields needed
for notice review. To repeat `notice-stage/` independently, use

```sh
python3 -B "$d/review_notices.py" --captures "$batch/recaptured" \
  --recipes "$w/bound/recipes.json" --base-recipes "$w/bound/base-recipes.json" \
  --evidence "$w/bound/evidence.json" --sources "$w/extracted/sources" \
  --out "$w/repeat" > "$w/repeat.json" || test "$?" -eq 1
diff -qr "$w/bound/notice-stage" "$w/repeat"
```

Omit `--public-part` because that option pins an older recovery. Check
response expansion, object bytes, actual source and patch use, ownership,
[debug coverage and replay](../../check_capture.md), sensitive data and
redistribution obligations independently. Keep the [target-specific review
notes](README.md#private-handoff) with the draft.

## Reproduce the offline tests

The full suite also uses GNU readelf. Fetch the public test data separately
on a connected machine, using the same scratch layout as the extractor.

```sh
base=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus
src=$base-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394
pub=$base/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
part=$pub/gentoo-debug/recovery-20261230/w001/part-01
(
  cd "$w"
  curl -qfsSL --retry 3 "$src/sources.parquet" -o sources.parquet
  curl -qfsSL --retry 3 "$src/configurations.parquet" -o configurations.parquet
  curl -qfsSL --retry 3 "$pub/objects.parquet" -o objects.parquet
  grep -E '  (sources|configurations)\.parquet$' cache/SHA256SUMS | sha256sum -c -
  echo '0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42  objects.parquet' | sha256sum -c -
  mkdir part-01
  cd part-01
  cp ../cache/part/SHA256SUMS .
  echo 'a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd  SHA256SUMS' | sha256sum -c -
  while read -r hash file; do
    curl -qfsSL --retry 3 --create-dirs "$part/$file" -o "$file"
  done < SHA256SUMS
  sha256sum -c SHA256SUMS
)
```

Then run both files offline. The optional `BIND_W30_2_GNU=1` test needs
merged-/usr x86-64 Linux with unprivileged bubblewrap, GCC, GNU ld.bfd,
zstd and system Python 3. Omit that variable on other machines.

```sh
WAVE30PART2_CACHE="$w/cache" python3 -B "$p/test_wave30part2.py" -v
WAVE30PART2_CACHE="$w/cache" BIND_W30_2_PUBLIC="$w" BIND_W30_2_GNU=1 \
  python3 -B "$p/test_bind_w30_2.py" -v
```

Without the environment variables the focused tests use small local fixtures.
The full run checks all eleven sources and thirteen USE configurations,
validates the complete pilot and compares its four overlapping license
texts. The two public links belong to fetchlog and genromfs, outside this
part. Tests use synthetic target records, including one with the pilot's
shared input metadata, to exercise both reviewer CLIs. The GNU test records
a small fixture link and a probe through `ld-capture.py` and `collect.py` in
a disposable offline root. It uses the local linker at the shim's expected
path and fixture compile metadata. These tests cannot establish which links
exist in a private capture.
