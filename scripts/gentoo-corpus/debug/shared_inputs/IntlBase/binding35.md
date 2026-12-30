# Bind IntlBase notices to selected debug inputs

`bind35.py` produces a private supplement for [notice review](../../review-notices.md).
It covers installed libraries from `net-dns/libidn2-2.3.8` and
`dev-libs/libunistring-1.4.2` only. It omits libnsl, target attribution,
package selections, roles and approval fields. All redistribution flags are false.

## Offline run

Use Python 3.11+, PyArrow 17+ and zstandard 0.22+ with a trusted checkout.
Keep completed, immutable captures and all outputs outside Git and public
staging. The binder reads local files only and never executes a captured command.

1. Follow [the IntlBase instructions](README.md). Set `work` to the original
   `intl_base.py` output directory with `notices/` and `upstream/`. The binder
   verifies both JSON files and every referenced text for matched owners.
2. Set `batch` to a private directory with `recaptured/` and the unedited
   [ownership draft](../../review-owners.md) at `draft.json`. Use the dataset
   root `objects.parquet` at the revision below. Each selected target needs
   `recaptured/category__package-version/{status,effective.json}`,
   `records/installed.json` and the original `records/links-bfd/*.json`
   under that same target directory. Keep probes and unselected records in place.
3. Supply the coordinator's UTF-8 `candidates.csv` with this exact header.

```csv
cpv,case_id,capture_sha256,record,output
```

Each row names the **target** CPV and one entry in
`packages[cpv].candidates`. Use its 24-hex case ID, the candidate key
(SHA-256 of the original JSON bytes), record basename and output verbatim.
Quote commas as CSV. Do not select by case ID alone. Duplicate IDs or digests
fail. Omit unselected targets from the CSV. Their directories are never read.

```sh
umask 077
d=scripts/gentoo-corpus/debug
j=$d/shared_inputs/IntlBase
python3 -B "$j/bind35.py" --work "$work" --captures "$batch/recaptured" \
  --draft "$batch/draft.json" --candidates "$batch/candidates.csv" \
  --out "$batch/intl35"
```

The default checks each target's `store/HH/SHA256.zst` if the store exists.
Use `--store DIR` for a shared store. A missing or corrupt object in an
available store fails. Without a store the binder compares the recorded
size and digest to the verified base and reports the missing byte check.

* Exit 0 means at least one owner matched. Read the gaps even on success.
* Exit 1 writes an empty supplement and gaps for a selection with no matches.
* Exit 2 signals an input, integrity or I/O error. Use a fresh destination
  outside the capture, store and extractor directories for each attempt.

## Review the join

`evidence.json` records SHA-256s for the draft and selection CSV. Its
`pins` cover the original extractor outputs, including the full recipe
array. Check `private_files_sha256` against this run's filtered
`base-recipes.json` and `gaps.json`. Keep all three files private.

Each matched CPV has a `bindings` entry. Each use preserves target, raw digest,
case, output, group (`inputs` or `response_files`), zero-based index and
exact path. The binder reruns `review_owners.scan` for selected targets and
checks the batch snapshot when all draft targets are present. It requires
successful debug builds, eligible GNU links in the exact target's build
directory, and installed ownership in agreement with the draft. Each top-level
`@file` argument must match the recorded response paths in order, including
repeats. For commands without response files, the capture shim's output
parser must also agree. The binder never expands captured response files.

Each library has a regular file, a soname link and an unversioned link under
`/usr/lib64`. The binder checks the real path, ordered symlink chain, byte
count and SHA-256. It also accepts leading Linux slashes, the pinned
`/lib64 -> usr/lib64` route and GCC's
`/usr/lib/gcc/x86_64-pc-linux-gnu/16/../../../../lib64/` spelling. It never
follows guest paths on the host. An inventory entry, basename or digest
alone cannot select an owner.

The installed package must match the recipe's BINPKGMD5, compiler flags,
INHERITED, LICENSE and USE exactly, plus CHOST, SLOT, BUILD_ID and BUILD_TIME
from the verified base. When present, EAPI, repository, LDFLAGS and
ebuild, environment or CONTENTS hashes must agree too.

The two base VDBs omit RESTRICT. Their saved build
environments explicitly declare `RESTRICT=""`. The supplement retains this
pinned value. A missing capture field stays JSON null in the observation
and produces a gap for that target. An explicit empty string stays empty.
Any conflicting value or explicit null fails. Verify the restriction
independently before making a decision.

Read `gaps.json` for unmatched records, absent owners, missing observations
and per-owner attribution work. Check libidn2's changed release ebuild,
Unicode data and Punycode conditions. Distinguish libunistring's library,
manual and gnulib terms. The source excerpts are partial. Verify the actual
build, historical eclasses, corresponding sources, release intersection,
capture completeness, privacy and replay independently.

Merge only `evidence.json`'s `owners[cpv]` into the corresponding private
notice evidence after comparing the same selected raw digests and exact
path assignments. Keep the target and other owners' evidence separate
until then. Resolve conflicts explicitly. `base-recipes.json` contains the
matching installed rows for that merge. Preserve the stage's relative
paths and bytes under the combined `--sources` directory. Run
`review_notices.py` on the combined inputs without `--public-part`, which
pins a different pilot. This supplement alone has no `packages` map.

## Pins and tests

The [corpus](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e)
pilot is `gentoo-debug/recovery-20261230/w001/part-01`. The
[sources](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394)
and base extraction are pinned through these original files.

| File | SHA-256 |
| --- | --- |
| `base-evidence.json` | `3d60eb65518ac11e29b697ab39065e03c41f76f4caa8aea940b96f135577c685` |
| `base-recipes.json` | `5ca3891f4ee0448bf4cb2995b88b9341ed4e7d32fa108366669a1ebf6e0b3cd9` |

Run `python3 -B "$j/test_bind35_IntlBase.py" -v` for local controls.
For the public tests set `public` to a scratch directory with the original
`inputs/base.tar` and `stage/` from the extractor. Fetch the following
public data separately on a connected machine.

```sh
set -eu
r=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
fetch_intl35_index() {
    curl -qfsSL --retry 3 --create-dirs "$r/$1" -o "$public/$2"
}
for part in pilot part-01 part-02
do
    dir=gentoo-debug/recovery-20261229-b/w012/$part
    if [ "$part" = pilot ]
    then
        dir=gentoo-debug/recovery-20261230/w001/part-01
    fi
    for f in SHA256SUMS provenance.json recipes.json packages.parquet invocations.parquet objects.parquet
    do
        fetch_intl35_index "$dir/$f" "$part/$f"
    done
done
fetch_intl35_index objects.parquet release/objects.parquet
fetch_intl35_index invocations.parquet release/invocations.parquet
fetch_intl35_object() {
    curl -qfsSL --retry 3 --create-dirs -r "$2" "$r/data/pack-$1.tar" \
      -o "$public/release/store/$(printf %.2s "$3")/$3.zst"
}
fetch_intl35_object 00003 118319104-118456630 81b3cbc990cbb309e7f994c2cd4f23c56dc49bbf4f92dec9f09bdd555c6925d2
fetch_intl35_object 00008 293596672-294346522 e29dc71bcf7b7cec60d3abfdad3d07baa763f0f95557c627226b9e295215ebdb
BIND35_PUBLIC="$public" python3 -B "$j/test_bind35_IntlBase.py" -v
```

The test checks 24 path spellings against all VDB claims in the base.
The two pilot cases use neither owner. The W012 parts at the same revision
have 14 and 10 links using both libraries. The tests project those public
rows into temporary capture fixtures, run both reviewers and check the
stored libraries. They also check 1,680 libidn2 and 1,943 libunistring
observations in the release index.

The projections use the published arguments and inputs and set `depfile`
to true for the fixture. The two pilot case IDs reproduce. All 24 W012
projections yield different IDs from the published ones, a possibility
described in the [pack contract](../../pack-contract.md). The tests reject
substitution of a W012 published ID for the recomputed one. Public rows
cannot recover private capture bytes, prove a private build or authorize
redistribution.
