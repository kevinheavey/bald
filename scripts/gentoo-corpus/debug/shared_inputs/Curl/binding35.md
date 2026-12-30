# Bind shared libcurl to selected private captures

`bind35.py` produces an offline [notice review](../../review-notices.md)
supplement for **net-misc/curl-8.23.0-r1**. It never selects cases on its
own. Keep the captures, draft, report and review stages outside Git and
public output. Use immutable local inputs and Python 3.11+ with PyArrow 17+
and zstandard. No network access is needed after preparing the public files.

## Run

Follow [the extractor instructions](README.md) through creation of
`$CURL_FIXTURE/draft`. The corpus revision is
`74401795299e7be1654b8dd0f72a8b41ab0f639e`, the pilot is
`gentoo-debug/recovery-20261230/w001/part-01` and the sources revision is
`d816a027f196fc4fa25e17e3fa50815deac0e394`. Use the root objects index
from that fixture for both commands.

From the checkout root, set `work` to a private directory and `captures`
to the completed [ownership snapshot](../../review-owners.md). Set
`target` to an exact consumer CPV. Use the unedited draft, repeating
`--cpv` for additional targets when creating it.

```bash
umask 077
d=scripts/gentoo-corpus/debug
c=$d/shared_inputs/Curl
objects=$CURL_FIXTURE/root-objects.parquet
python3 -B "$d/review_owners.py" --captures "$captures" --cpv "$target" \
  --release-objects "$objects" --out "$work/owners.json"
```

Choose `digest` explicitly from `packages[target].candidates` after inspecting
the original record. It is the lowercase SHA-256 of the raw JSON bytes.
Repeated case IDs can have distinct capture hashes. Release case IDs never
select private records. Repeat `--select TARGET DIGEST` for more links.

```bash
python3 -B "$c/bind35.py" --curl "$CURL_FIXTURE/draft" \
  --draft "$work/owners.json" --captures "$captures" \
  --release-objects "$objects" --select "$target" "$digest" \
  --out "$work/curl-supplement.json"
```

Add `--store DIR` for a shared capture store. Otherwise the tool checks
each consumer's `store/HH/SHA256.zst` when its store directory exists.
It verifies complete Zstandard frames, decompressed length and SHA-256 of
libcurl. Without a local store, `store_verified: false` and a gap mark a
match based only on capture metadata. Verify the original bytes separately.

## What the report establishes

* The three JSON byte pins in `OUTPUTS` authenticate the unchanged extractor
  output. Each of its ten text files is checked against that pinned evidence.
  Run the public test below to reproduce the pins.
* A fresh ownership scan, the pinned release intersection and inventory
  reproduce the entire draft and snapshot. The tool rehashes selected raw
  records, installed.json and effective.json. A failed target status blocks
  the join. `build_status` is 0 for a recorded success and null if the status
  is absent. The consumer's effective flags stay separate from
  the installed library's flags.
* The exact installed row must match the base VDB. `INSTALLED` hashes
  `json.dumps(row, sort_keys=True).encode()` using the CPV and every present
  field in [collect.py](../../../collect.py) after stripping outer whitespace.
  The public test reads these members from the verified base tar. Build ID
  is `1`, BUILD_TIME is `1794762955` and BINPKGMD5 is
  `78edd4bea3c58b0773010ed5029f79ce`. LICENSE is `BSD curl ISC`, RESTRICT
  is `test` and the complete USE string excludes test. Missing or changed
  fields block reuse.
* Each binding records the original path, group and zero-based index.
  The raw spelling must be one of the four release spellings, including
  literal double slashes and GCC traversal. The candidate owner and installed
  claims for path, symlink and real file must agree. Check the single link to
  `libcurl.so.4.8.0`, the exact real path, 881136 bytes and SHA-256
  `982cd519891785e185fdd156555c3d033fa66a6f70263bac495980cf32a91765`.
  A response file cannot establish a library match. `other_inputs` counts
  unrelated files by group, all outside this supplement.

Exit 0 writes a new private file (0600) with just the pinned Curl entry
in `owners`. Exit 1 writes diagnostics with empty `owners` if nothing matches
or any selected Curl observation conflicts. Inspect `records[].issues` and
`gaps` even when some bindings match. Exit 2 signals bad arguments,
stale or invalid inputs, failed integrity checks or I/O errors. Discard
any partial file.

For matching inputs only, merge the owner into separate notice evidence.
Retain its source paths under `--sources` from `$CURL_FIXTURE/draft/sources`
and the corresponding row from `base-recipes.json`. Omit `--public-part`
because the reviewer pins an older pilot. Check every binding against the
independently reviewed target, raw digest and verbatim input assignment.
Supply all other owners, recipes, notices and selected packages separately.
The supplement always leaves `packages` empty and `redistributable` false.

Review the [source and attribution gaps](README.md) independently. The source
index lacks this CPV and the extractor's curl.se URL falls outside the packer's
accepted source URLs. An anonymous download from the
[Gentoo mirror](https://distfiles.gentoo.org/distfiles/56/curl-8.23.0.tar.xz)
returned the same 2,990,916 bytes as curl.se (SHA-256
`8dadd7d2536a314f982ad05a651b713f426bf7d02cc2c76cffb9796f2218e6c5`).
Keep the pinned recipe unchanged and review any mirror recipe separately.
The installed ebuild and pilot tree ebuild differ.
The join cannot prove the original patch application, rebuild, signature,
capture authenticity, replay, complete attribution or redistribution rights.

## Offline controls

Run `python3 -B "$c/test_bind35_Curl.py" -v` for the small fixtures.
Setting `CURL_FIXTURE` also re-extracts the public evidence and checks all
2921 shared occurrences and eight same-CPV negatives with digest
`67571d8762e7367e681205f9aa4262e90053ca9db45d1412904f1b83b4eef213`.

For the debug controls, download these additional public files once.

```bash
set -euo pipefail
export CURL_BIND35_SHARDS="$CURL_FIXTURE"
b=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
p=$b/gentoo-debug/recovery-20261230/w001/part-01
s=$b/gentoo-debug/recovery-20261229-b/w012/part-01
mkdir -p "$CURL_BIND35_SHARDS/sibling"
for f in invocations.parquet packages.parquet; do
  curl -qfsSL "$p/$f" -o "$CURL_BIND35_SHARDS/pilot-$f"
done
for f in SHA256SUMS invocations.parquet packages.parquet recipes.json; do
  curl -qfsSL "$s/$f" -o "$CURL_BIND35_SHARDS/sibling/$f"
done
python3 -B "$c/test_bind35_Curl.py" -v
```

Neither pilot link uses Curl. The sibling has 16 matching GNU debug links
across glyr, scmpc and curlftpfs, with 14 plain and two GCC traversal paths.
The test reconstructs temporary records, depfile indicators and partial
installed maps from pinned public data. All four Curl notices stage while
the targets remain uncovered. These fixtures cannot supply original private
capture hashes or any approvals.
