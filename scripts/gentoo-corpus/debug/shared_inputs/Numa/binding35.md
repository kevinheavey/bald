# Bind libnuma notices to selected debug links

Run from the repository root with Python 3.11+, PyArrow 17+ and zstandard
0.22+. Use private directories outside Git. Keep captures, selections,
reports and logs local. Binding reads an immutable snapshot offline and
runs no captured commands.

## Prepare the public evidence

Set `w` to an existing scratch directory. Only the [fetch step](README.md)
needs network access. Skip it when the public cache is already present.

```sh
set -eu
umask 077
d=scripts/gentoo-corpus/debug
p=$d/shared_inputs/Numa
bash "$p/fetch.sh" "$w/public"
python -B "$p/extract.py" "$w/public" "$w/work"
```

The public inputs come from `kheavey/gentoo-linker-corpus` revision
`74401795299e7be1654b8dd0f72a8b41ab0f639e` and
`kheavey/gentoo-linker-corpus-sources` revision
`d816a027f196fc4fa25e17e3fa50815deac0e394`. The pilot is
`gentoo-debug/recovery-20261230/w001/part-01`. The binder pins the exact
`mapping.json`, `base-recipes.json` and `evidence.json` bytes produced by
`extract.py` from `cba60a30cdc143651a683b98d2468cd6e6293238` and checks all
11 referenced files under `Numa/`. Keep this output intact for `--work`.

## Select private links

Set `private` to the batch directory. Use an unedited
[ownership draft](../../review-owners.md). To generate one, set `target`
to the exact **consumer** CPV and repeat `--cpv` for other consumers.

```sh
python -B "$d/review_owners.py" --captures "$private/recaptured" \
  --cpv "$target" --release-objects "$w/public/root-objects.parquet" \
  --out "$private/draft.json"
```

Create `$private/candidates.csv` with this exact UTF-8 header.

```csv
cpv,case_id,capture_sha256,record,output
```

Select from `packages[cpv].candidates`. Each key is the SHA-256 of the
original JSON bytes. Copy the 24-hex case ID, record basename including
`.json` and output verbatim. Quote commas per CSV rules. Select each case
ID, digest and per-target filename once. Never substitute a published case
ID or a reconstructed record for a private capture.

For each selected `recaptured/CATEGORY__PF/` supply `effective.json`,
`records/installed.json` and the selected `records/links-bfd/*.json`.
Any siblings present must also match the draft. Other targets and
unselected records can stay behind. Supply `status` and `store/` when
available. The binder checks a present status for success and verifies
the compressed library object in `store/HH/SHA256.zst` against its raw
size and digest. Use `--store DIR` to require a shared store instead.
Without a store only the captured metadata can be compared.

```sh
out=$private/bound-numa
status=0
python -B "$p/bind35.py" --work "$w/work" --captures "$private/recaptured" \
  --draft "$private/draft.json" --candidates "$private/candidates.csv" \
  --out "$out" || status=$?
test "$status" -le 1
python -m json.tool "$out/gaps.json"
```

Use a fresh destination with an existing parent. Exit 2 rejects invalid
inputs, stale selections, corrupt objects or staging errors. Exit 1 writes
a draft with owner issues. Exit 0 means the selected libnuma occurrences
matched mechanically. All results still require review.

## Match and review

* The binder regenerates the ownership proposals and checks installed and
  effective metadata hashes, raw identity, GNU link status, build directory,
  inputs and response files. It checks the snapshot checksum when every
  draft target is present in the selection. It requires the pinned library's
  release match and leaves unrelated release matches unchecked. Check
  `@file` expansion separately inside the guest.
* Require the installed `sys-process/numactl-2.0.19`, build `7`, `LICENSE=GPL-2`
  and `USE=abi_x86_64 amd64 elibc_glibc kernel_linux`. Other available build
  fields must agree with the pinned dependency GPKG, including build time
  `1794152084` and the Portage binary identifier. The target's own build is
  different. The saved environment has empty `RESTRICT`. If the installed
  field is missing, the supplement omits `restrict` and the notice reviewer
  reports it as unknown. An explicit conflicting value blocks the owner.
* The 277 release inputs across 12 consumers use `/usr/lib64/libnuma.so`
  or `/usr/lib64/libnuma.so.1`. The only extra spelling is the literal
  `/usr/lib/gcc/x86_64-pc-linux-gnu/16/../../../../lib64/libnuma.so`
  from the pinned irqbalance shard below. Require the exact link chain,
  resolved `/usr/lib64/libnuma.so.1.0.0`, installed ownership and 59,904
  bytes with SHA-256
  `4435b6d72f1632d3acb219b6cbf5d2a9b31b8ac4fe9504882b1a15c6de0bcdd7`.
  No basename inference or arbitrary path normalization is allowed.
* `gaps.json` records selections, pins, build fields and omissions, each
  occurrence with its owner evidence, issues, warnings and uncovered paths.
  Check `snapshot_checked`, `status_checked` and `store_checked`. A mismatch,
  unresolved libnuma claim, response-file use, selected numactl target or
  absence of a match withholds the entire owner. Review other owners separately.

`evidence.json` contains at most one `owners` entry, an empty `packages`
map and the draft snapshot and CSV hash. For the same selection only,
compare the entry and the notice-only `base-recipes.json` row with the
coordinator's records. Resolve conflicts and missing fields independently.
Merge only applicable evidence, preserving `sources/Numa/` under the
[notice reviewer's](../../review-notices.md) `--sources` root. Supply the
coordinator's own target recipes and reviewed record lookup. Omit
`--public-part` because it pins another pilot. Never use the supplement
as an approval. It grants no roles, ownership attestations or rights.

Check actual linked source coverage, the SGI GPL v2 bitmask routines within
the LGPL v2.1 library, attribution, corresponding sources and relinking.
No linking exception is assumed. The demo's STREAM terms are outside this
mapping. Check build history, replay, privacy and distribution separately.

## Offline tests

`python -B "$p/test_bind35_Numa.py" -v` runs local fixtures. For public checks,
also install GNU readelf, cache the complete pilot under `$w/pilot` and
place `SHA256SUMS`, `invocations.parquet` and `recipes.json` from each of
these pinned dataset directories under `$w/indexes/gentoo-debug/`, retaining
their relative paths. The tests pin all six manifests.

```text
recovery-20261229/w017/part-02
recovery-20261229/w020/part-02
recovery-20261229-b/w006/part-02
wave-20261228-c/g04
wave-20261228/g22
```

```sh
NUMA_FIXTURE="$w/public" NUMA_PILOT="$w/pilot" NUMA_DEBUG="$w/indexes" \
  python -B "$p/test_bind35_Numa.py" -v
```

The pilot's two links have 38 input occurrences and no libnuma match.
The other shards have six matching uses in four consumers and five uses
of a different build-local library in numactl. Only the irqbalance recipe
gives an explicit dependency build ID. Tests project published fields into
temporary records, reconstruct owner maps and depfile status and compute
new raw hashes. A separate explicit-empty restriction fixture exercises
notice staging. No public projection establishes private raw identities.

### Exact rebuild check

Optionally set `NUMA_REBUILD` to a local `recaptured` root as well. This
test expects a fresh complete `sys-apps__irqbalance-1.9.5/` with store and
status. It generates a new draft in scratch, verifies its raw selection and
compares the case ID, input paths, sizes, hashes and output digest with the
pinned `recovery-20261229/w017/part-02` case `1ddcef62b49df511bc3a0a99`.
It expects the observed missing installed `RESTRICT`. Other rebuilds can
differ, so run this check only for an exact reproduction.

During verification, offline Portage installed the pinned numactl build 7
and glib build 11 in a disposable copy of the release runtime. The shard's
`-O0 -g -pipe` source build with `numa` enabled reproduced all 33 link inputs
and the output. [check_capture.py](../../check_capture.md) confirmed a
byte-identical GNU replay. The current shard validator rejects this older
shard's nested notice paths. Its manifest and 174 packed objects were checked
separately. The specified recovery-20261230 pilot passed the full validator.
