# Bind wave 30 part 6 notices to private debug links

Use Python 3.11+, PyArrow 17+ and zstandard 0.22+. Run from the checkout
root. Keep captures, drafts, selections, diagnostics and generated files in
private scratch outside Git. The binder reads local files only.

## Prepare the source evidence

Use the [committed extractor](README.md). On a connected machine, populate
a public cache in a fresh scratch directory. The fetch uses anonymous curl.

```sh
set -eu
umask 077
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave30part6
w=$(mktemp -d)
python3 -B "$p/extract_wave30part6.py" --fetch "$w/cache" "$w/seed"
```

The source release is `kheavey/gentoo-linker-corpus-sources` at
`d816a027f196fc4fa25e17e3fa50815deac0e394`. The pilot is
`gentoo-debug/recovery-20261230/w001/part-01` in
`kheavey/gentoo-linker-corpus` at
`74401795299e7be1654b8dd0f72a8b41ab0f639e`.

Take the public cache offline. Set `w` to the local scratch directory
containing it. With the same `d` and `p` as above, regenerate the evidence.

```sh
umask 077
python3 -B "$p/extract_wave30part6.py" "$w/cache" "$w/extracted"
```

Pass the **extractor output directory** as `--work`. Its original
`evidence.json` must hash to
`e10bad7b05d3cc429913afd7ab22ce0bd013453e67f0e10b39512f980a7a896f`.
Keep its `sources/wave30part6/` tree intact. The notice reviewer checks
every selected upstream excerpt and license text against that evidence.

## Select private records offline

Set `batch` to a completed, immutable private snapshot. Supply the original
[ownership draft](../../review-owners.md) before any decisions. Only
selected targets need local capture directories.

```text
$batch/
  draft.json
  candidates.csv
  recaptured/<category>__<pf>/
    effective.json
    records/installed.json
    records/links-bfd/<record>.json
```

Use this exact UTF-8 CSV header.

```csv
cpv,case_id,capture_sha256,record,output
```

Select rows from `packages[cpv].candidates[capture_sha256]`. Use the exact
CPV including revision, 24 lowercase hex case ID, 64 lowercase hex SHA-256
of the original JSON bytes, record basename including `.json` and verbatim
output path. Quote commas. Multiple links per CPV are allowed. Case IDs
and digests must be unique across the selection, and filenames within
each package. Rows for other CPVs are counted and skipped. Select at
least one of the 11 targets.

```sh
out="$w/bound"
status=0
python3 -B "$p/bind_captures.py" --captures "$batch/recaptured" \
  --draft "$batch/draft.json" --candidates "$batch/candidates.csv" \
  --work "$w/extracted" --out "$out" || status=$?
test "$status" -le 1
python3 -m json.tool "$out/gaps.json"
```

Use a new output directory under an existing private parent, outside
`--captures` and `--work`. Exit 2 rejects invalid evidence or a staging
failure. Exit 1 installs a private draft with open notice issues. Exit 0
means the mechanical notice checks found no issues. **Every result needs
human review.**

## Read the evidence

* `evidence.json` binds selected archive and member provenance, exceptions,
  owner suggestions, record identities and original byte hashes. The
  notice reader calls its digest lookup `packages[cpv].approved`. No role,
  ownership attestation or redistribution permission is issued.
* `recipes.json` and `base-recipes.json` project only captured notice and
  selection fields. Missing RESTRICT stays absent, including for a target
  with a previous installation. An explicit empty string stays empty.
  Conflicting observations and fetch, mirror or bindist restrictions
  reject the binding.
* `gaps.json` includes the notice review's `issues`, `warnings`, file
  digests and `uncovered` paths grouped by owner as
  `[target, capture_sha256, inputs or response_files, path]`. Check
  `shared_owners`, `unknown_restrict` and `unselected_targets` separately.
  Gather independent notices and restriction evidence for installed owners.
  Inspect the [package-specific caveats](README.md#coordinator-review),
  possible generators and all build-root assignments.
* `notice-stage/` contains draft notices and LICENSES.md. To repeat the
  [notice review](../../review-notices.md) use the two recipe arrays,
  `--evidence "$out/evidence.json"`, `--sources "$w/extracted/sources"`
  and the same captures with a fresh destination. Omit `--public-part`
  because its fallback pins a different pilot. Keep stdout private.

The adapter verifies installed and effective hashes, exact target identity,
successful GNU link metadata, probe exclusions, regenerated case IDs and
the full selected ownership candidates including response files. Each
link needs a target-owned input. Unresolved and conflicting suggestions
fail. The binder checks effective LICENSE and compares
captured A and USE against the archive and source configurations. Yasm has
two valid USE sets. Missing A, USE or status raises a warning. If present,
status must be zero and compile archive observations must agree. A mixed
batch can lack the other packages' installed inventories. In that case
`snapshot_checked` is false and only selected evidence is checked.

These checks do not authenticate a capture, read response file contents,
verify object bytes or debug producers, replay links, establish linked
source membership or decide rights. Check the actual build, archive bytes,
patches, host data, exceptions and source obligations independently.

## Offline tests

For all integrations also install GNU readelf. Prepare the following
public fixtures on the connected machine after the extractor fetch.
The tests verify the indexes against the pinned release hashes.

```sh
hf=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus
base=$hf/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
src=$hf-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394
pilot=$base/gentoo-debug/recovery-20261230/w001/part-01
for name in sources.parquet configurations.parquet; do
  curl -qfsSL "$src/$name" -o "$w/cache/$name"
done
for name in objects.parquet invocations.parquet; do
  curl -qfsSL "$base/$name" -o "$w/$name"
done
mkdir "$w/part-01"
(
  cd "$w/part-01"
  cp ../cache/part/SHA256SUMS .
  echo 'a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd  SHA256SUMS' | sha256sum -c -
  while read -r hash file; do
    curl -qfsSL --create-dirs "$pilot/$file" -o "$file"
  done < SHA256SUMS
  sha256sum -c SHA256SUMS
)
```

Run the tests offline. Omit both variables for the small fixture controls.

```sh
WAVE30PART6_CACHE="$w/cache" python3 -B "$p/test_wave30part6.py" -v
WAVE30PART6_CACHE="$w/cache" BIND_W30_6_PUBLIC="$w" python3 -B "$p/test_bind_w30_6.py" -v
```

The pilot validates two public cases for fetchlog and genromfs. Neither
belongs to part 6. The release layout test projects 207 probe and 141
other output locations onto test GNU metadata. The 11 target bindings use
synthetic records and real extracted notices. No public link supplies a
private capture identity.
