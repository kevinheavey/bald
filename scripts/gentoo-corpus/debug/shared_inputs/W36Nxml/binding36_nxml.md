# Join private GNU ld captures to libnxml evidence

[bind36.py](bind36.py) follows the selection and supplement format of
`shared_inputs/Flex/bind35.py` on `rollup/corpus`, inspected at
`ca3a4f9d342e103ae84558f77ea1d178a98a9e02`. It runs from this checkout
without a rollup checkout. It reuses the [wave 32 capture checks](../../pilot/wave32part05/bind_captures.py)
and [ownership scanner](../../review-owners.md). It is offline.

## Inputs and command

Follow the [recovery guide](README.md) to populate `$work/stage` and
`$work/cache` and set `py`, `d` and `p`. Set `batch` to the private
directory containing `recaptured/`. For each selected consumer keep the
complete immutable `recaptured/category__package-version/` snapshot,
including `status`, `effective.json`, `records/installed.json` and all
`records/links-bfd/*.json`. Use the original unedited draft. For example,
to create one for the two consumers in the release data, run

```sh
umask 077
"$py" -B "$d/review_owners.py" --captures "$batch/recaptured" \
  --cpv net-libs/libmrss-0.19.4 --cpv net-news/rsstail-2.2 \
  --release-objects "$work/cache/objects.parquet" --out "$batch/draft.json"
```

Independently select eligible links in `$batch/candidates.csv`. Use UTF-8
and this exact header.

```csv
cpv,case_id,capture_sha256,record,output
```

Take the digest key from `packages[cpv].candidates` and copy its 24-hex
case ID, record basename and output verbatim. The digest covers the
original raw GNU link JSON. Public Parquet rows cannot supply that digest.
Quote fields containing commas. Use distinct IDs and hashes across the CSV
and distinct record names per consumer. Keep libnxml’s own target review
separate from a batch treating it as an installed dependency.

```sh
"$py" -B "$p/bind36.py" --work "$work/stage" \
  --captures "$batch/recaptured" --draft "$batch/draft.json" \
  --candidates "$batch/candidates.csv" --out "$batch/nxml-supplement.json"
```

Use a new file, created with mode 0600. By default the binder checks
`store/HH/SHA256.zst` inside each target. Use `--store DIR` for one shared
store. Complete zstd frames, uncompressed size and SHA-256 must agree.
A wholly absent per-target store permits a metadata-only observation.
An absent or corrupt object in a required store fails the run when
checking an otherwise matching use.

| Exit | Meaning |
| ---: | --- |
| 0 | At least one use matched, the stores checked out and recorded RESTRICT was explicitly empty. Human checks still apply. |
| 1 | Written report has no match, a conflict, missing private RESTRICT or missing per-target store evidence. Inspect `gaps`. |
| 2 | Invalid input, failed build, stale draft, integrity or I/O error. Discard any partial output. |

## What to inspect

* The binder checks the release report pin, both subsidiary JSON digests,
  all seven original texts, the Gentoo license and the comparison text.
  It rescans each selected target, including exclusions and unselected
  records. `snapshot_checked` is true only for a complete matching batch.
  With a subset, checks cover selected metadata, candidates and owner
  observations. Unselected inventories and the full snapshot remain open.
  Only membership of the pinned object in `release_matches` is checked.
* Require successful GNU bfd links, exact target and working directory,
  matching direct response file records, effective LICENSE, USE and
  RESTRICT, and the last applicable `-O0` and `-g`, `-g2` or `-g3` in both
  compiler flag fields. This is a metadata check. Run the separate
  [capture gate](../../check_capture.md) for DWARF and replay.
* Compare `targets` against `reference`. Matching uses require the exact
  installed CPV, slot, build time, binary IDs, repository, build flags,
  EAPI, eclasses, terms and USE. The installed real path must resolve
  to this owner. `uses` records the input group, zero-based position,
  capture digest, proposed owner, proof, path, real path, symlinks,
  size, object digest and store check. The accepted literal spellings are
  `/usr/lib64/libnxml.so` and
  `/usr/lib/gcc/x86_64-pc-linux-gnu/16/../../../../lib64/libnxml.so`.
  The latter was observed in both local GNU consumer builds. Both must
  record the one link from `/usr/lib64/libnxml.so` to `libnxml.so.0.18.6`
  and the full real path `/usr/lib64/libnxml.so.0.18.6`. Basenames,
  other aliases, response-file claims and contradictory evidence cannot
  establish a match. One conflict withholds the owner across all selected
  targets.
* The GPKG lacks a RESTRICT member. Its saved environment declares
  `RESTRICT=""`. The root packages index may default absent values to
  empty. Missing private RESTRICT stays missing in the supplement. In
  the local consumer builds `collect.py` omitted it for both consumers.
  Check the installed package independently, including [effective restrictions](../../effective-restrictions.md).
  A nonempty private value conflicts with this build.
* Collection normally omits the installed ebuild and environment hashes.
  Any supplied `ebuild_sha256`, `gpkg_sha256`, `build_environment_sha256`
  or `environment_sha256` must match the corresponding GPKG reference.
  Portage rewrote `environment.bz2` during local installation. A different
  hash needs independent inspection and the binder withholds the owner.

## Notice review

Use only a relevant `owners[cpv]` entry in separate, private
[notice evidence](../../review-notices.md). Retain its warnings and
resolve conflicts first. Supply the consumer owners, selected packages,
target recipes and all other required owners separately. Use the recovery
stage as `--sources`, or preserve its relative paths and hashes in a
combined source directory. Omit `--public-part` because the reviewer pins
an older pilot. `stage/base-recipes.json` can supply the installed side
of **notice review only**. The location describes GPKG metadata. This
dependency was absent from the base VDB. Establish the actual installed
recipe and provenance separately before metadata review or packing.

A selected owner always has `redistributable=false`. The supplement
contains no package decisions, role assignments or approvals. Inspect
actual build history, source completeness, conflicting LGPL wording,
privacy, replay and redistribution requirements separately.
