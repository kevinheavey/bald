# Bind wave 33 part 03 notices to private captures

Run from the Bald checkout with Python 3.11+, PyArrow 17+ and zstandard
0.22+. The binder reads local files only. Keep the completed capture
snapshot immutable. Keep the batch, drafts, extracted texts, diagnostics
and outputs in private scratch outside Git and public staging.

## Prepare public inputs separately

Follow the [part 03 extractor guide](README.md). For a fresh public cache
on a connected machine, run

```sh
set -eu
umask 077
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave33part03
w=$(mktemp -d)
rev=d816a027f196fc4fa25e17e3fa50815deac0e394
cache="$w/cache/$rev"
python3 -B "$p/extract_wave33part03.py" --fetch "$cache" "$w/seed"
```

The extractor pins `kheavey/gentoo-linker-corpus-sources` at `$rev` and
`kheavey/gentoo-linker-corpus` at
`74401795299e7be1654b8dd0f72a8b41ab0f639e`,
`gentoo-debug/recovery-20261230/w001/part-01`. Only the public cache
needs to reach the offline machine. Set the same shell variables there
with `w` pointing to private scratch. To reproduce the extractor output
offline, run

```sh
python3 -B "$p/extract_wave33part03.py" "$cache" "$w/extracted"
```

`--work` takes this **extracted directory**. An existing extraction also
works. Keep `sources/wave33part03/` and the original `evidence.json` together.
The latter's SHA-256 is
`8e221d30ea927fb3177db17347c66393c869046074783abe349b91c5f9f75e4f`.
It pins all seven owners, the archive inventories, excerpt and generic
text hashes, exceptions and file-level questions. The notice reviewer
checks the actual bytes of each selected text. Its optional
`--public-part` pins an older shard, so leave that option off.

## Bind offline

Set `batch` to the local batch directory. Use the original, unedited
[ownership draft](../../review-owners.md) from `review_owners.py`.
The inputs may also live separately.

```text
$batch/
  draft.json
  candidates.csv
  recaptured/<category>__<pf>/
    effective.json
    records/installed.json
    records/links-bfd/<record>
```

The UTF-8 CSV must start with this exact header.

```csv
cpv,case_id,capture_sha256,record,output
```

Select rows from `packages[cpv].candidates`. Use the exact category and
version including revision, 24-digit lowercase hex case ID, 64-digit
lowercase key hashing the original record bytes, JSON basename and
verbatim output. Preserve path spellings and CSV quoting. Case IDs
normalize compiler temporaries, so different records can share an ID.
Choose at most one per ID. Repeated selected hashes or filenames within a
target also fail. Other CPVs are counted and skipped. At least one row must
match this part. Only selected CPVs need capture directories.

```sh
umask 077
out="$w/bound"
status=0
python3 -B "$p/bind_captures.py" --captures "$batch/recaptured" \
  --draft "$batch/draft.json" --candidates "$batch/candidates.csv" \
  --work "$w/extracted" --out "$out" || status=$?
test "$status" -le 1
python3 -m json.tool "$out/gaps.json"
```

* **Exit 2** rejects inconsistent inputs, an existing destination or an
  I/O failure. Use a fresh directory name under an existing parent.
* **Exit 1** writes a private draft with notice issues. Check `issues`,
  `shared_owners`, `unknown_restrict` and `uncovered` in `gaps.json`.
  Each uncovered path gives target, raw digest, input group and spelling.
* **Exit 0** means the mechanical notice checks found no issues. Always
  review `warnings`, `source_gaps` and `unselected_targets`. For example,
  xwax's ebuild says GPL-2 while the upstream release records a change to
  GPL version 3. Keep it on hold for review.

The binder checks the original link, installed and effective hashes and
a zero build status when present. It rejects configure probes, failed or
incomplete GNU links, inconsistent owners and unresolved paths. It reruns
the ownership resolver including response files and compares each selected
candidate and owner observation. Only a selection covering every draft
CPV can recheck the global snapshot. Subsets set `whole_snapshot_checked`
to false because the checksum includes every installed inventory.

The target LICENSE must match the extractor. If recorded, compile `A`
must match all distfile basenames, including supplements, and USE must
match one of the 11 pinned configurations. Missing A or USE gives a
warning. Missing effective or installed RESTRICT stays unknown, even
if another build records an empty string. An observed empty string is
preserved. Conflicting known values and fetch, mirror or bindist block
binding. Shared owners need independent notices and installed evidence.

`evidence.json` preserves selected archive provenance, the draft and CSV
hashes, metadata hashes and owner suggestions. The notice reviewer's
`packages[cpv].approved` key selects raw digests for coverage only.
No roles or approvals are issued. All owners remain unapproved for
redistribution. The two recipe arrays contain private projections for
[notice review](../../review-notices.md). To reproduce `notice-stage/`,
use a new destination.

```sh
status=0
python3 -B "$d/review_notices.py" --captures "$batch/recaptured" \
  --recipes "$out/recipes.json" --base-recipes "$out/base-recipes.json" \
  --sources "$w/extracted/sources" --evidence "$out/evidence.json" \
  --out "$w/repeat" > "$w/repeat.json" || status=$?
test "$status" -le 1
diff -qr "$out/notice-stage" "$w/repeat"
```

Verify build-root and generator suggestions, response expansion, actual
source and patch use, stored object bytes, producers, replays, privacy and
rights separately. The binder never executes captures or opens paths named
by linker arguments.

## Offline tests

Run `python3 -B "$p/test_bind_w33_03.py" -v` for the small fixtures.
The full tests also need GNU readelf and the following **public** files.
Prepare these on the connected machine after the initial extractor fetch.
The ownership reviewer uses the dataset root object index.

```sh
base=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus
release=$base/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
pilot=$release/gentoo-debug/recovery-20261230/w001/part-01
for file in configurations.parquet sources.parquet
do
  curl -qfsSL --retry 3 "$base-sources/resolve/$rev/$file" -o "$cache/$file"
done
curl -qfsSL --retry 3 "$release/objects.parquet" -o "$w/objects.parquet"
echo "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42  $w/objects.parquet" | sha256sum -c -
(
  cd "$cache/part"
  echo 'a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd  SHA256SUMS' | sha256sum -c -
  while read -r hash file
  do
    curl -qfsSL --retry 3 --create-dirs "$pilot/$file" -o "$file"
  done < SHA256SUMS
  sha256sum -c SHA256SUMS
)
```

Then run both suites offline. They verify the source indexes, public pilot
and extracted notices. The public cases belong to fetchlog and genromfs.
Both are outside this part. Only temporary fixtures stand in for the seven
targets' private records.

```sh
export WAVE33PART03_CACHE="$cache" WAVE33PART03_RELEASE="$w/cache"
export WAVE33PART03_PILOT="$cache/part" WAVE33PART03_OBJECTS="$w/objects.parquet"
python3 -B "$p/test_wave33part03.py" -v
python3 -B "$p/test_bind_w33_03.py" -v
```
