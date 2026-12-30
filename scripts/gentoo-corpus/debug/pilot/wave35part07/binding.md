# Bind wave 35 part 07 notices to private captures

Use Python 3.11+, PyArrow 17+ and zstandard 0.22+ from the Bald checkout.
Keep the immutable batch, caches, diagnostics and **all** outputs in private
scratch outside Git and public staging. The binder works offline. It reads
capture metadata without executing the recorded commands, opening guest
paths or expanding response files.

## Prepare the source evidence

Use the [committed extractor](README.md) for LCDF Typetools, QGit,
Audacious Plugins and Yarock. Only the public cache preparation needs
network access and curl. Skip the fetch with a populated cache.

~~~sh
set -eu
umask 077
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave35part07
w=$(mktemp -d)
python3 -B "$p/extract.py" --fetch "$w/cache" "$w/seed"
~~~

On the offline machine, set `w` to the private scratch directory containing
`cache/` and use the same `d` and `p`. Each output directory must be new.

~~~sh
python3 -B "$p/extract.py" "$w/cache" "$w/extracted"
~~~

`--work` takes the **extracted directory**. Keep `sources/wave35part07/`
beside the two original indexes. The binder pins their SHA-256s.

| File | SHA-256 |
| --- | --- |
| `owners.json` | `45f9e2e56049ef0a13ec41284f4c9118575f009cefac1bfc8da61b1a15b51d54` |
| `members.json` | `8412ff6fecf812956d8f2682346985b303702b32304e8d52af681f084b70b865` |

These indexes cover `kheavey/gentoo-linker-corpus-sources` at
`d816a027f196fc4fa25e17e3fa50815deac0e394` and
`kheavey/gentoo-linker-corpus` at `74401795299e7be1654b8dd0f72a8b41ab0f639e`,
`gentoo-debug/recovery-20261230/w001/part-01`. The notice reviewer checks
the original bytes of each selected excerpt and license text.

## Bind offline

Set `batch` to the completed local batch. Use the **unedited**
[ownership draft](../../review-owners.md) with an empty `approved` map for
each target. The three input paths can also live separately.

~~~text
$batch/
  draft.json
  candidates.csv
  recaptured/<category>__<pf>/
    status                         optional, must read 0 if present
    effective.json
    records/installed.json
    records/links-bfd/<record>
~~~

Use this exact UTF-8 CSV header.

~~~csv
cpv,case_id,capture_sha256,record,output
~~~

Take each row from `packages[cpv].candidates`. Preserve the CPV including
revision, the 24 lowercase hex digits of the case ID, the 64 lowercase
hex digits of the key hashing the **raw JSON bytes**, the `.json` basename
and the output spelling. Quote commas as CSV. Case IDs normalize some
temporary names. Select at most one capture per ID. Repeated selected
digests or filenames within a target also fail. Other CPVs are counted and
skipped. At least one row must select a part 07 target.

~~~sh
umask 077
out="$w/bound"
status=0
python3 -B "$p/bind_captures.py" --captures "$batch/recaptured" \
  --draft "$batch/draft.json" --candidates "$batch/candidates.csv" \
  --work "$w/extracted" --out "$out" || status=$?
test "$status" -le 1
python3 -m json.tool "$out/gaps.json"
~~~

* **Exit 2** rejects invalid input, an existing destination or a staging
  error. Choose a new name under an existing parent.
* **Exit 1** leaves a private draft with notice issues. Check `issues`,
  `shared_owners` and `unknown_restrict`. Each `uncovered` entry identifies
  the target, raw digest, input group and verbatim path for that owner.
* **Exit 0** means the mechanical notice checks found no issues. Always
  review `warnings`, `unselected_targets` and the per-archive `source_gaps`
  queues for unselected code and missing terms or credit markers.

The binder verifies the raw installed, effective and link hashes, checks
CPV and GNU link identity, and rejects probes, failed and incomplete links.
It recomputes each selected candidate and every used owner observation,
including response files. It requires a target-owned input and rejects
unresolved, conflicting and cross-target ownership. Only selected CPVs
need local directories. The draft checksum covers every installed inventory.
For a subset, `snapshot_checked` is false and the global checksum remains
unverified.

Effective LICENSE must match the pinned source. When present, compile `A`
must list exactly the indexed distfiles, including Gentoo Ice for Audacious,
and USE must match an indexed configuration. Missing A or USE produces a
warning. Missing effective or installed RESTRICT stays unknown. A previous
installation or another target cannot fill it. An observed empty string
stays empty. Conflicting known restrictions and `fetch`, `mirror` or
`bindist` block binding.

`evidence.json` ties the source and selection hashes to each chosen record,
its suggested input owners, their terms and the matching configurations.
`packages[cpv].approved` selects raw digests for the notice reader only.
No roles or approvals are issued. Every owner remains unapproved for
redistribution. `recipes.json` and `base-recipes.json` contain only the
fields needed for private [notice review](../../review-notices.md).
To repeat the notice step, leave off `--public-part`, which pins an older
manifest.

~~~sh
repeat=0
python3 -B "$d/review_notices.py" --captures "$batch/recaptured" \
  --recipes "$out/recipes.json" --base-recipes "$out/base-recipes.json" \
  --sources "$w/extracted/sources" --evidence "$out/evidence.json" \
  --out "$w/repeat" > "$w/repeat.json" || repeat=$?
test "$repeat" -eq "$status"
diff -qr "$out/notice-stage" "$w/repeat"
~~~

Verify the store, replays, response expansions, generated files, actual
linked sources and patches independently. Resolve shared-owner notices,
the [package-specific questions](README.md#review-before-any-distribution),
corresponding source, privacy and redistribution rights before any release.

## Offline tests

Run `python3 -B "$p/test_bind_w35_07.py" -v` for temporary fixtures alone.
Pass `"$w/cache"` to also run the real extractor and check all seven source
configurations. For the complete tests, also install GNU readelf and
prepare the following public files separately on a connected machine.

~~~sh
base=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
pilot=$base/gentoo-debug/recovery-20261230/w001/part-01
curl -qfsSL --retry 3 "$base/objects.parquet" -o "$w/objects.parquet"
echo "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42  $w/objects.parquet" | sha256sum -c -
mkdir "$w/part-01"
(
  cd "$w/part-01"
  curl -qfsSL --retry 3 "$pilot/SHA256SUMS" -o SHA256SUMS
  echo 'a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd  SHA256SUMS' | sha256sum -c -
  while read -r hash file
  do
    curl -qfsSL --retry 3 --create-dirs "$pilot/$file" -o "$file"
  done < SHA256SUMS
  sha256sum -c SHA256SUMS
)
~~~

Run the two suites offline.

~~~sh
python3 -B "$p/test_wave35part07.py" "$w/cache" -v
BIND_W35_07_PART="$w/part-01" BIND_W35_07_OBJECTS="$w/objects.parquet" \
  python3 -B "$p/test_bind_w35_07.py" "$w/cache" -v
~~~

The public pilot covers fetchlog and genromfs. The tests validate that
shard and reuse its shared input metadata in a synthetic fixture. All four
part 07 targets use temporary capture records. The tests establish no
private build results or review decisions.
