# Bind wave 35 part 01 notices to private captures

Run from the Bald root with Python 3.11+, PyArrow 17+ and zstandard 0.22+.
Use a private scratch directory outside Git. Keep the captures, selection,
draft, logs and all outputs there. Only the public preparation steps need
network access. The binder reads local files and produces an unreviewed draft.

## Prepare the public inputs

Use the [committed extractor](README.md). On a connected machine, populate
the cache anonymously. Skip this step if the cache is already complete.

```sh
set -eu
umask 077
w=$(mktemp -d)
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave35part01
python3 -B "$p/extract.py" --fetch "$w/cache" "$w/seed"
```

The extractor verifies the five exact CPVs, eight USE configurations and
seven distfiles at `kheavey/gentoo-linker-corpus-sources` revision
`d816a027f196fc4fa25e17e3fa50815deac0e394`. It compares shared license texts
with `kheavey/gentoo-linker-corpus` revision
`74401795299e7be1654b8dd0f72a8b41ab0f639e`,
`gentoo-debug/recovery-20261230/w001/part-01`. The public pilot covers
fetchlog and genromfs. It supplies no raw captures for these five targets.

With the cache offline, rebuild into a new directory.

```sh
python3 -B "$p/extract.py" "$w/cache" "$w/extracted"
```

Pass **the extractor output directory** as `--work`. Keep `sources/` intact.
The binder pins the original bytes of both indexes.

| File | SHA-256 |
| --- | --- |
| `owners.json` | `e90c114d1e78261fb8269210ccee9854b3fa29c913aacdfdff9ba78569f10c82` |
| `members.json` | `940319a371695148544ae20a1e50407c285a86f2cc5838302fb4b99b02b93ed7` |

## Bind offline

Use an immutable snapshot and the original [ownership draft](../../review-owners.md).
Set `batch` to the private batch directory. The three inputs can also be
supplied separately.

```text
$batch/
  draft.json
  candidates.csv
  recaptured/<category>__<pf>/
    status
    effective.json
    records/installed.json
    records/links-bfd/<record>
```

Use this exact UTF-8 CSV header. Select one row per desired link from
`packages[cpv].candidates` in the draft.

```csv
cpv,case_id,capture_sha256,record,output
```

Keep the complete version and revision, 24 lowercase hex case ID, 64
lowercase hex candidate key (SHA-256 of the original record bytes),
`.json` basename and literal output spelling. Quote commas as CSV.
A case ID can recur across different captures. Select each ID and digest
once, and each filename once per CPV. At least one row must select this
part. Rows for other parts are counted and skipped without opening their
capture directories.

```sh
status=0
python3 -B "$p/bind_captures.py" --captures "$batch/recaptured" \
  --draft "$batch/draft.json" --candidates "$batch/candidates.csv" \
  --work "$w/extracted" --out "$w/bound" || status=$?
test "$status" -le 1
python3 -m json.tool "$w/bound/gaps.json"
```

Use a new destination under an existing private parent. Exit 2 rejects
invalid data or an I/O failure. Exit 1 writes a draft with notice issues.
Exit 0 means the mechanical notice checks passed. **Both drafts require
human review.** Keep diagnostics private.

The binder rehashes the selected records and both metadata files. It
recomputes the GNU link candidates with `review_owners.py`, including
original input and response paths, case IDs, ownership suggestions and
observed terms. It rejects probes, failed or incomplete links, duplicate
paths, conflicting or unresolved owners and links without a target-owned
input. It checks direct `@file` order and visible output arguments. Verify
response expansion separately. Guest paths are never opened on the host.

The stripped compile LICENSE must match the pinned expression. Captured A
and nonempty installed distfile lists must match all archive basenames,
including the ScummVM Tools Debian tarball and PNG. Captured USE must match
one indexed configuration. Missing A, USE or status produces a warning.
A present status must indicate success. Conflicting known terms and fetch,
mirror or bindist restrictions block binding. An absent RESTRICT stays
unknown even if a previous installation or another build has a value.
An explicit empty string remains empty.

Source identity alone cannot establish ownership. For example,
`net-libs/libnice-0.1.24` shares the plugin's archive and LICENSE expression.
When it supplies an installed input to `media-plugins/gst-plugins-libnice-0.1.24`,
its attribution still needs separate review.

## Read the private output

* `evidence.json` binds the source and capture hashes, draft snapshot, CSV,
  per-build observations, exact link identities and owner suggestions.
  `packages[cpv].approved` is the [notice reader's](../../review-notices.md)
  selection key. No role is assigned. Every `redistributable` stays false.
* `recipes.json` and `base-recipes.json` contain only the captured fields
  needed for notice review. The reader stages `notice-stage/` using the
  selected upstream excerpts and license texts. Its optional `--public-part`
  refers to a different manifest and is omitted.
* `gaps.json` lists `issues`, `shared_owners`, `unknown_restrict` by build
  and `uncovered` paths by owner, CPV, digest and input group. A mixed draft
  can lack other targets' inventories. Check `snapshot_checked` to see
  whether the global checksum could be recomputed. Inspect `warnings` for
  generated-file hints, alternatives and exceptions.
* `source_gaps` lists unselected code, supplemental source files and
  obligations for each selected target. The supplemental pieces are hashed
  separately and stay out of the combined notices. See `members.json` for
  their individual ranges and hashes.

To repeat the notice check with the same inputs, run

```sh
status=0
python3 -B "$d/review_notices.py" --captures "$batch/recaptured" \
  --recipes "$w/bound/recipes.json" --base-recipes "$w/bound/base-recipes.json" \
  --sources "$w/extracted/sources" --evidence "$w/bound/evidence.json" \
  --out "$w/repeat" > "$w/repeat.json" || status=$?
test "$status" -le 1
```

Check the actual linked sources, generated objects, installed dependencies,
patches, complete corresponding source, restrictions, exception eligibility
and sensitive paths separately. Binding does not inspect the object store,
replay a link, verify DWARF or authorize redistribution.

## Offline tests

Run `python3 -B "$p/test_bind_w35_01.py" -v` for the small capture fixtures.
Passing `"$w/cache"` before `-v` adds real extraction and staging checks.
For the full run, also install GNU readelf and GNU patch. On the connected
machine, finish the public pilot cache and fetch the root object index.

```sh
rev=74401795299e7be1654b8dd0f72a8b41ab0f639e
part=gentoo-debug/recovery-20261230/w001/part-01
url=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/$rev
(
  cd "$w/cache/$rev/$part"
  echo 'a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd  SHA256SUMS' | sha256sum -c -
  while read -r hash file; do
    test -f "$file" || curl -qfsSL --create-dirs "$url/$part/$file" -o "$file"
  done < SHA256SUMS
  sha256sum -c SHA256SUMS
)
curl -qfsSL "$url/objects.parquet" -o "$w/objects.parquet"
echo "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42  $w/objects.parquet" | sha256sum -c -
```

Then run both suites offline. The full binding test validates the pilot,
reconstructs temporary records for both public links and checks the case
IDs and input owners. It verifies that neither CPV selects this part.
The private review workflow uses synthetic target links and the real
extracted notices.

```sh
python3 -B "$p/test_wave35part01.py" "$w/cache" -v
BIND_W35_01_OBJECTS="$w/objects.parquet" python3 -B "$p/test_bind_w35_01.py" "$w/cache" -v
```
