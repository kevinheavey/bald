# Bind selected LZ4 and Zstd inputs to notice evidence

Run `bind35.py` offline with Python 3.11+, PyArrow 17+ and zstandard 0.22+.
Keep captures, inventory, drafts, selection and output private, outside Git
and any public stage. Use an immutable snapshot. The output supplies
individual `owners` entries for [notice review](../../review-notices.md).
It makes no selection, ownership or redistribution decisions.

## Prepare the inputs

Run from the Bald root. Set `work` and `batch` to existing private directories.
Use [the Compress extractor](README.md) once to prepare the pinned input.
Skip this step if `--work` already points to its unchanged output. Fetching
the public files needs anonymous network access. The join itself is offline.

```sh
umask 077
d=scripts/gentoo-corpus/debug
p=$d/shared_inputs/Compress
bash "$p/fetch.sh" "$work/cache"
python3 -B "$p/extract.py" "$work/cache" "$work/extracted"
```

The [corpus](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e)
pilot `gentoo-debug/recovery-20261230/w001/part-01` pins the release indexes,
base image and [sources](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394).
The join checks both exact extractor files below and the SHA-256 of every
referenced upstream notice and Gentoo license text under `--work`.

| File | SHA-256 |
| --- | --- |
| evidence.json | `8ded47e520bbe8d1fb980f8ae48a4f03d580763d30c9ff0fa7251c0a3e2c0536` |
| base-recipes.json | `716ce80b3020dd9500e9e6c2665d9931abdabcfaa5ad2d41e78e1539064b157d` |

Use the unedited [review_owners.py draft](../../review-owners.md) made with
the verified **root** `$work/cache/objects.parquet`. For example, repeat
`--cpv` for each consumer in the batch.

```sh
python3 -B "$d/review_owners.py" --captures "$batch/recaptured" \
  --cpv "$consumer" --release-objects "$work/cache/objects.parquet" \
  --out "$batch/draft.json"
```

Supply the selected links in `$batch/candidates.csv`. Use UTF-8, normal CSV
quoting and this exact header.

```csv
cpv,case_id,capture_sha256,record,output
```

For each row use the consuming target CPV and the key of its
`packages[cpv].candidates` entry (SHA-256 of the **original JSON bytes**).
Copy the 24-hex case ID, JSON basename and output spelling verbatim.
Select once per case ID and digest. A case ID alone can repeat. Restored
public links can have different IDs from their published rows.

## Run the private join

```sh
out="$batch/bound-compress"
python3 -B "$p/bind35.py" --work "$work/extracted" \
  --captures "$batch/recaptured" --draft "$batch/draft.json" \
  --candidates "$batch/candidates.csv" --out "$out"
```

Use a fresh destination under an existing directory. Each selected
`recaptured/category__package-version` needs successful `status` (0),
`effective.json`, `records/installed.json` and `records/links-bfd/*.json`.
The join reruns the ownership scanner, checks metadata hashes, candidate
identity and path proposals, draft observations, the target's Portage
build directory, GNU link result and effective terms. It compares the
top-level response file list to linker arguments in order.
For links without response files it checks the output against the arguments
using the collector's parser. Probes and unlisted links cannot supply matches.

When every draft CPV is selected, the join recomputes the snapshot from
the fresh scan and the draft's release-match list. A subset requires only
the selected targets' directories and leaves the full snapshot unchecked.
The join checks both pinned library digests independently of the draft.
It does not rescan the entire release index.

When a target has a `store/`, the join decompresses and checks the selected
library against its exact size and SHA-256. Use `--store DIR` for a shared
store with the same `HH/SHA256.zst` layout. Absent stores leave a metadata
comparison only, marked `store_verified: false` in the private report.
The store check accepts multiple complete frames. Missing matching objects,
truncation, extra frames and wrong content in a detected or supplied store
fail the run.

For each observed owner the join checks the exact installed CPV, flags
including literal LICENSE, USE and RESTRICT, build ID and time, BINPKGMD5,
SLOT, CHOST, CFLAGS, CXXFLAGS, LDFLAGS, INHERITED, repository and EAPI.
The additional build identifiers come from the verified LZ4 GPKG and Zstd
base VDB. BINPKGMD5 identifies the Portage package.
The archive and object pins use SHA-256.

| Owner | Build ID | Build time | BINPKGMD5 | LICENSE | RESTRICT |
| --- | --- | --- | --- | --- | --- |
| app-arch/lz4-1.11.1 | 2 | 1796721136 | 4013d9eed340757a05f4b35101d35adb | BSD-2 GPL-2 | test |
| app-arch/zstd-1.6.0 | 1 | 1795972454 | f3d698b537a87d23794461d07009f777 | &#124;&#124; ( BSD GPL-2 ) | test |

Each match also needs an installed claim for the raw or real path,
agreement with the draft, an exact raw spelling in `path_counts`, the
recorded real path and ordered symlinks, matching size and SHA-256 and
membership in the draft's release matches. The merged-`/usr` directory
links resolve before `..`. The join never follows guest paths on this host.
It checks repeated occurrences and response files independently. A response
file cannot establish library use. Unlisted aliases, missing fields, other
builds, or even one contradictory use withhold the entire owner across
the selection. A conflicting summary LICENSE also withholds the owner.
A draft target cannot double as an installed owner. The other owner remains
independently eligible.

## Inspect the result

* **0** writes at least one matched owner with no conflicting uses.
* **1** writes a report and any independently matched entries when a
  relevant use is withheld or neither owner occurs.
* **2** rejects invalid inputs, stale drafts, integrity errors or I/O failures.
  Use a new output path on each attempt.

Read `gaps.json` first. It gives each owner's status, expected build,
per-target observations, missing private ebuild and environment hashes,
and outstanding checks. Each input or response file is identified by target,
capture SHA-256, group and zero-based index.

`evidence.json` has matching owners only. Its packages map stays empty,
`review_required` stays true and every `redistributable` is false.
`base-recipes.json` projects only notice fields. LZ4 is a runtime dependency
GPKG and has no base VDB location here. Keep these projections out of packing.

Before combining results, check `binding_sha256` in `evidence.json` against
the two accompanying files. Compare `draft_sha256` and `candidates_sha256`
in `gaps.json` with the original private files. These hashes help detect
swapped runs. The notice reviewer does not verify them.

```sh
sha256sum "$out/gaps.json" "$out/base-recipes.json" \
  "$batch/draft.json" "$batch/candidates.csv"
```

For a mechanical check supply the separate target recipe array. Expect
reviewer exit 1 for missing target evidence and selections.

```sh
python3 -B "$d/review_notices.py" --captures "$batch/recaptured" \
  --recipes "$batch/recipes.json" --base-recipes "$out/base-recipes.json" \
  --sources "$work/extracted" --evidence "$out/evidence.json" \
  --out "$batch/compress-notices" > "$batch/compress-review.json"
```

For combined review, merge only the matched owner entries into the separate
private evidence for the **same selected records**. Preserve the relative
source paths and hashes. Resolve conflicting entries and supply all other
owners, recipes and package selections separately. Omit `--public-part`
because that option pins an older pilot. Verify the actual installations,
build environments, source correspondence, exceptions and attribution gaps
in [the extractor notes](README.md#private-review). No rebuild, replay,
host scan, signature verification, legal clearance or approval is performed.

## Reproduce the tests

Run `python3 -B "$p/test_bind35_Compress.py" -v` for temporary fixtures.
For the offline integration test, use the cache from above and first fetch
these small extra **public** inputs into `work` separately.

```sh
hf=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus
corpus=$hf/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
src=$hf-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394
(
  set -eu
  cd "$work"
  curl -qfsSL "$corpus/packages.parquet" -o packages.parquet
  curl -qfsSL "$src/configurations.parquet" -o configurations.parquet
  for f in recipes.json base-recipes.json root-symlinks.json invocations.parquet; do
    curl -qfsSL --create-dirs "$corpus/gentoo-debug/recovery-20261230/w001/part-01/$f" -o "pilot/$f"
  done
  for pair in blosc:w005/part-01 ugrep:w003/part-04 borg:w008/part-04; do
    for f in SHA256SUMS packages.parquet recipes.json invocations.parquet \
             objects.parquet base-recipes.json provenance.json; do
      curl -qfsSL --create-dirs "$corpus/gentoo-debug/recovery-20261229/${pair#*:}/$f" -o "${pair%%:*}/$f"
    done
  done
  debug=$corpus/gentoo-debug/recovery-20261229
  curl -qfsSL "$debug/w003/part-04/dependencies.json" -o ugrep/dependencies.json
  debug_frame() {
    curl -qfsSL --retry 3 --max-filesize 1048576 -r "$3-$(($3+$4-1))" \
      "$debug/$1/data/pack-00000.tar" -o "$2.zst"
  }
  debug_frame w005/part-01 blosc/lz4      4878336  89518
  debug_frame w005/part-01 blosc/zstd     6182400 301031
  debug_frame w003/part-04 ugrep/lz4    106175488  89518
  debug_frame w003/part-04 ugrep/zstd   158955008 301031
  debug_frame w003/part-04 ugrep/zstd32 142109184 295226
  debug_frame w008/part-04 borg/lz4       3002880  93315
  debug_frame w008/part-04 borg/zstd     13154304 301031
)
BIND35_PUBLIC="$work" python3 -B "$p/test_bind35_Compress.py" -v
COMPRESS_CACHE="$work/cache" python3 -B "$p/test_compress.py" -v
```

The integration test regenerates the pinned outputs, checks the build
identifiers, source configurations and all 1,521 LZ4 and 4,121 Zstd
shared occurrences in the root index, plus eight excluded 32-bit Zstd uses.
Root dependency rows match USE, SLOT, build time and BINPKGMD5 for 49 of
50 LZ4 consumers and all 161 Zstd consumers. The four LZ4 occurrences for
`net-libs/wandio-4.2.6` are LLD inputs with no LZ4 entry in that package's
dependency list. Ten of the 181 distinct consumers have failed package
builds. The occurrence totals include probes and other unselected links.

The test checks seven debug object ranges against the corresponding pinned
indexes, including the ELF class, and runs the CLI and both reviewers with
temporary records reconstructed from public rows. The inventory combines
public build and dependency metadata. The status and depfile fields are
test fixtures.

| Public observation | Expected supplement |
| --- | --- |
| Pilot fetchlog and genromfs, 38 inputs | Neither owner |
| Release librdkafka `e672c2b35960a549bb077015` | Both |
| Debug c-blosc2 | Both |
| Debug ugrep and ugrep-indexer, both Zstd ABIs | LZ4 only |
| Debug borgbackup, same LZ4 CPV and path with rebuilt bytes | Zstd only |
| All seven records selected together | Neither owner |

These checks cannot establish the contents of any private capture.
