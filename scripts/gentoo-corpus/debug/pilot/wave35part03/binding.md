# Bind wave 35 part 03 notices to private captures

Run from the Bald checkout with Python 3.11+, PyArrow 17+ and zstandard
0.22+. Use a completed, immutable capture snapshot. Keep the batch, working
files, diagnostics and results in private scratch outside Git and public
staging. The binder uses local files only. It runs no captured commands.

## Prepare the public files separately

On a connected machine, follow the [extractor guide](README.md) or use
the commands below. Skip the fetch for a populated cache.

```sh
set -eu
umask 077
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave35part03
w=$(mktemp -d)
python3 -B "$p/extract.py" --fetch "$w/cache" "$w/seed"
```

The extractor checks `kheavey/gentoo-linker-corpus-sources` at
`d816a027f196fc4fa25e17e3fa50815deac0e394` and the public pilot below.
Take the populated cache offline. With the same variables set, reproduce
the extraction in a new directory.

```sh
python3 -B "$p/extract.py" "$w/cache" "$w/extracted"
```

Pass **`$w/extracted`** as `--work`. Keep the original `owners.json`,
`members.json` and `sources/wave35part03/` together. The binder pins both
[JSON digests](README.md#pins-and-checks). The notice reviewer checks
each selected excerpt and license text against those pins.

## Bind offline

Set `batch` to a private batch directory. Use the original, unedited
[ownership draft](../../review-owners.md). The three inputs may also live
separately. The capture root is the directory containing the CPV directories.

```text
$batch/
  draft.json
  candidates.csv
  recaptured/<category>__<pf>/
    effective.json
    records/installed.json
    records/links-bfd/<record>
    status                        if retained
    archives                      if retained
```

Select a subset of `packages[cpv].candidates` in a UTF-8 CSV with this header.

```csv
cpv,case_id,capture_sha256,record,output
```

Use the exact CPV including revision, the 24-digit lowercase hex case ID,
the 64-digit lowercase key hashing the **original record bytes**, the
`.json` basename and the verbatim output. Quote commas as CSV. Multiple
links per CPV are allowed. Select each case ID and digest once, and each
filename once per CPV. Different raw records can share a case ID. Rows
outside the five target CPVs are counted and skipped. At least one row
must select this part. Only selected CPVs need local capture directories.

```sh
status=0
python3 -B "$p/bind_captures.py" --captures "$batch/recaptured" \
  --draft "$batch/draft.json" --candidates "$batch/candidates.csv" \
  --work "$w/extracted" --out "$w/bound" || status=$?
test "$status" -le 1
python3 -m json.tool "$w/bound/gaps.json"
```

| Exit | Result |
| --- | --- |
| 2 | Invalid or inconsistent evidence, I/O failure or a reused output path. No new draft installed. Choose a new destination under an existing private parent. |
| 1 | Draft written with shared-owner notice gaps or unknown RESTRICT. |
| 0 | Draft written without mechanical notice issues. Human review is still required. |

The binder rehashes the selected raw JSON, installed inventory and effective
flags. It regenerates the complete ownership candidate, including input and
response paths, digests, resolver evidence and the canonical case ID. It
checks the Portage build directory, captured identities, GNU link outcome,
visible output argument and response order. It rejects configure probes
(including libgaminggear's libnotify try-compile), failed builds, unresolved
or cross-target owners, and links lacking a target-owned ordinary input.

Effective LICENSE must match the extraction. A recorded compile `A` and
any retained `archives` observations must name the single pinned distfile.
USE must match a complete indexed configuration when recorded. Either
libgaminggear configuration is valid. Missing A, USE or status produces a
warning. A previous installation cannot supply missing build flags.
Conflicting known terms and `fetch`, `mirror` or `bindist` block binding.

## Inspect the private draft

* `evidence.json` records revision and archive pins, draft and CSV hashes,
  metadata hashes, owner observations and selected paths. The [notice
  reviewer](../../review-notices.md) uses `packages[cpv].approved` only
  to select raw digests. No role is assigned. Every redistribution flag
  stays false.
* `recipes.json` and `base-recipes.json` project the recorded fields for
  notice review. Missing RESTRICT is omitted. Observations preserve it
  as JSON null. An explicit empty string stays empty. A known restriction
  in one build cannot fill an unknown value for the same owner in another.
* `gaps.json` lists `issues`, `shared_owners`, `unknown_restrict` by owner
  and target, and `uncovered` paths as target, raw digest, group and path.
  Inspect `warnings`, including generator hints and package-specific notes,
  and `unselected_code` from the member inventories. When the selection
  omits draft CPVs, `snapshot_checked` is false because the global checksum
  needs every installed inventory. Selected rows are still checked.
* `notice-stage/` contains draft attachments. To repeat the notice step
  independently, use the same inputs and a new output path. Omit
  `--public-part` because the reviewer pins an older pilot.

```sh
python3 -B "$d/review_notices.py" --captures "$batch/recaptured" \
  --recipes "$w/bound/recipes.json" --base-recipes "$w/bound/base-recipes.json" \
  --sources "$w/extracted/sources" --evidence "$w/bound/evidence.json" \
  --out "$w/repeat" > "$w/repeat.json" || test "$?" -eq 1
```

Check the [outstanding review](README.md#outstanding-review), actual linked
members, changed and generated sources, installed owners, response expansion,
object bytes, build roles, replay, privacy and license obligations separately.
Binding cannot establish source completeness or authorize redistribution.

## Reproduce the offline tests

The small fixtures run with `python3 -B "$p/test_bind_w35_03.py" -v`.
For all tests, also install GNU readelf and complete the public cache on
the connected machine before going offline.

```sh
rev=74401795299e7be1654b8dd0f72a8b41ab0f639e
base=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/$rev
part=gentoo-debug/recovery-20261230/w001/part-01
curl -qfsSL "$base/objects.parquet" -o "$w/cache/$rev/objects.parquet"
echo "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42  $w/cache/$rev/objects.parquet" | sha256sum -c -
(
  cd "$w/cache/$rev/$part"
  echo 'a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd  SHA256SUMS' | sha256sum -c -
  while read -r digest file; do
    test -e "$file" || curl -qfsSL --create-dirs "$base/$part/$file" -o "$file"
  done < SHA256SUMS
  sha256sum -c SHA256SUMS
)
```

Run both suites offline.

```sh
python3 -B "$p/test_wave35part03.py" "$w/cache" -v
python3 -B "$p/test_bind_w35_03.py" "$w/cache" -v
```

The public pilot covers fetchlog and genromfs. Neither belongs to this
part. The tests validate both public cases separately, use synthetic links
for all five targets and exercise both reviewer CLIs with the pilot's
shared input metadata. No private captures are needed.
