# Bind wave 35 part 06 notices to private captures

Run from the Bald root with Python 3.11+, PyArrow 17+ and zstandard 0.22+.
Use a trusted checkout and immutable, completed captures. Keep inputs,
extracted notices, diagnostics and outputs in private scratch outside Git
and public staging. The binder reads local files only.

## Prepare the public inputs

On a connected machine, populate the cache with the [committed
extractor](README.md). It checks the [source release](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394)
and [pilot](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01).
The root object index is for creating an ownership draft and running
the full tests. No credentials are needed.

```sh
set -eu
umask 077
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave35part06
w=$(mktemp -d)
python3 -B "$p/extract.py" --fetch "$w/cache" "$w/seed"
rev=74401795299e7be1654b8dd0f72a8b41ab0f639e
base=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/$rev
curl -qfsSL --retry 3 "$base/objects.parquet" -o "$w/objects.parquet"
echo "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42  $w/objects.parquet" | sha256sum -c -
```

For the optional full pilot test, also finish caching the shard. Verify the
manifest before using its paths. No downloaded script is run.

```sh
part=gentoo-debug/recovery-20261230/w001/part-01
(
  cd "$w/cache/$rev/$part"
  echo 'a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd  SHA256SUMS' | sha256sum -c -
  while read -r hash file; do
    if [ ! -e "$file" ]; then
      curl -qfsSL --retry 3 --create-dirs "$base/$part/$file" -o "$file"
    fi
  done < SHA256SUMS
  sha256sum -c SHA256SUMS
)
```

Take the cache offline. Recreate the extraction in a fresh directory.

```sh
python3 -B "$p/extract.py" "$w/cache" "$w/extracted"
```

Use this output as `--work`. Keep `owners.json`, `members.json` and
`sources/wave35part06/` together. The binder pins the two JSON files to
the exact SHA-256 values in the [extractor notes](README.md). The notice
reviewer checks every selected excerpt and license text against those pins.

## Select and bind offline

Set `batch` to the private batch directory on the capture machine. Each
selected category/package-version (CPV) has a directory with its slash
replaced by two underscores. The following example shows one target.

```text
$batch/
  draft.json
  candidates.csv
  recaptured/app-text__crwx-ng-0.3.1-r3/
    status
    archives
    effective.json
    records/installed.json
    records/links-bfd/<record>.json
```

Use the original [ownership draft](../../review-owners.md) with empty
approval maps. To create one locally, repeat `--cpv` for the desired
targets from `app-text/crwx-ng-0.3.1-r3`, `dev-util/geany-2.1`,
`media-gfx/sane-frontends-1.0.14-r7` and `media-sound/volumeicon-0.5.1-r2`.

```sh
python3 -B "$d/review_owners.py" --captures "$batch/recaptured" \
  --cpv app-text/crwx-ng-0.3.1-r3 --release-objects "$w/objects.parquet" \
  --out "$batch/draft.json"
```

Use this exact UTF-8 CSV header.

```csv
cpv,case_id,capture_sha256,record,output
```

Select rows from `packages[cpv].candidates`. The key hashes the **original
record bytes**. Copy the 24-character lowercase hex case ID, 64-character
lowercase hex digest, JSON basename including its suffix and verbatim
output. Quote commas using CSV quoting. A case ID may recur across raw
captures. Select at most one such record. Selected IDs and hashes must
be unique, and filenames must be unique per CPV. At least one row must
match this part. Other CPVs are counted and skipped without reading
their capture directories.

```sh
out=$batch/bound-w35-06
status=0
python3 -B "$p/bind_captures.py" --captures "$batch/recaptured" \
  --draft "$batch/draft.json" --candidates "$batch/candidates.csv" \
  --work "$w/extracted" --out "$out" || status=$?
test "$status" -le 1
python3 -m json.tool "$out/gaps.json"
```

Choose a new destination under an existing private directory outside
both input trees. Exit 2 rejects invalid input or a staging failure.
Exit 1 writes a draft with open notice issues. Exit 0 means the mechanical
notice checks passed. **Every draft still requires independent review.**

The binder verifies the raw installed and effective metadata hashes,
the target, the Portage working directory and each selected GNU link.
It recomputes the complete ownership candidate, including the case ID,
inputs, ordered direct response paths and owner suggestions. Probes,
failed or incomplete links, edited choices and unresolved, conflicting
or cross-target owners fail. The effective LICENSE must match the
extraction. A recorded `A` must name the pinned archive and `USE` must
match an indexed configuration. Both crwx-ng variants, with and without
`test`, are valid. Compile archive observations and any nonempty
`target_distfiles` list from collect.py must agree as well. A present
`status` must be zero. Missing `status`, `A` or `USE` produce warnings.

## Review the private output

* `evidence.json` records the CSV, draft and extractor hashes, source pins,
  snapshot, metadata digests and per-target observations. The [notice
  reviewer](../../review-notices.md) calls its raw digest lookup
  `packages[cpv].approved`. This only selects records. No role is assigned
  and every `redistributable` value is false.
* `recipes.json` and `base-recipes.json` project recorded terms for
  notice review. Missing RESTRICT stays unknown, distinct from an explicit
  empty string. A previous installation or another target's observation
  cannot fill the gap. Conflicting known values, `fetch`, `mirror` and
  `bindist` block binding.
* `gaps.json` lists `issues`, `warnings`, `shared_owners`, `unknown_restrict`
  by owner and target, and `uncovered` entries by target, raw digest,
  input group and exact path. Review `unselected_targets` and
  `unselected_code` against `members.json`. The global snapshot checksum
  requires every draft target's inventory. For a subset, `snapshot_checked`
  is false and selected links and owner observations are still checked.
* `notice-stage/` holds draft notices and `LICENSES.md`. To repeat just
  the notice review, omit `--public-part` because it pins an earlier
  pilot.

```sh
python3 -B "$d/review_notices.py" --captures "$batch/recaptured" \
  --recipes "$out/recipes.json" --base-recipes "$out/base-recipes.json" \
  --sources "$w/extracted/sources" --evidence "$out/evidence.json" \
  --out "$batch/repeat" > "$batch/review.json" || test "$?" -eq 1
```

Review response expansion, generator hints, installed owners and shared
notices separately. Check the [package-specific gaps](README.md), including
embedded artwork, generated sources, SANE exceptions and relinking duties.
This step cannot prove which source members entered a link. It never opens
guest argument paths, verifies store objects, recomputes the release
intersection, runs a build or replay, or authorizes distribution.

## Offline tests

Run `python3 -B "$p/test_bind_w35_06.py" -v` for small fixtures alone.
For the full run use the public inputs above, GNU readelf and GNU patch.

```sh
WAVE35PART06_CACHE="$w/cache" WAVE35PART06_OBJECTS="$w/objects.parquet" \
  python3 -B "$p/test_bind_w35_06.py" -v
python3 -B "$p/test_wave35part06.py" "$w/cache" -v
```

The public pilot covers fetchlog and genromfs. The tests validate the
original shard separately and exercise both reviewer CLIs using 18 shared
input observations from a pilot link. Synthetic link records cover all
four assigned CPVs against the real extraction. No pilot target, case
identity or approval is transferred.
