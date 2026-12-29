# Bind wave 32 part 11 captures to notice evidence

Run offline with Python 3.11+ and PyArrow 17+ in a trusted checkout. Keep
the entire batch, output and diagnostics private and outside Git. The
adapter checks the hashes of the sibling extractor and targets.json from
Gentoo32Attribution11 at `953a2ed6aaa78125d81dc4d9376e4a3a53f0e0ae`.
Both files must be present. See the [source recipe](README.md) for the
per-package decisions and remaining attribution questions.

## Local inputs

Use a completed, immutable snapshot. The batch can contain other parts
and more records than the selection.

```text
batch/
  draft.json
  candidates.csv
  recaptured/
    <category>__<pf>/
      effective.json
      records/installed.json
      records/links-bfd/<record>.json
work/
  SHA256SUMS
  distfiles/<bucket>/<archive>
  gentoo/<category>/<package>/Manifest
  gentoo/<category>/<package>/<pf>.ebuild
  gentoo/licenses/<token>
  Linux-syscall-note
```

`--work` is the read-only source mirror accepted by
`extract_wave32part11.py --mirror`. Copy original bytes from
`kheavey/gentoo-linker-corpus-sources` at
`d816a027f196fc4fa25e17e3fa50815deac0e394`. Keep the full SHA256SUMS.
Only selected targets need their archives, Manifests, exact ebuilds and
license texts. Use targets.json for paths, license alternatives and
additional texts. All nine together need Artistic, BSD, GPL-1, GPL-2,
GPL-3, ISC, LGPL-2 and LGPL-2.1. For libnetfilter_conntrack also place the
[SPDX v3.26.0 text](https://cdn.jsdelivr.net/gh/spdx/license-list-data@v3.26.0/text/Linux-syscall-note.txt)
at `work/Linux-syscall-note` as pinned by the extractor.

For example, stage the msmtp subset from an existing local snapshot
using GNU cp. Run commands from the checkout root.

```sh
set -eu
umask 077
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave32part11
batch=/private/batch
src=/private/pinned-sources
work=/private/work
mkdir "$work"
(
  cd "$src"
  cp --parents SHA256SUMS distfiles/af/msmtp-1.8.34.tar.xz \
    gentoo/mail-mta/msmtp/Manifest gentoo/mail-mta/msmtp/msmtp-1.8.34.ebuild \
    gentoo/licenses/GPL-3 gentoo/licenses/LGPL-2.1 "$work"
)
```

Use the unedited [ownership draft](../../review-owners.md). If starting
from the existing local captures, generate it once, repeating `--cpv` as
needed. Verify the dataset root objects index separately.

```sh
objects=/private/release/objects.parquet
echo "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42  $objects" | sha256sum -c -
python -B "$d/review_owners.py" --captures "$batch/recaptured" \
  --cpv mail-mta/msmtp-1.8.34 --release-objects "$objects" --out "$batch/draft.json"
```

Supply the coordinator's UTF-8 CSV with this exact header.

```csv
cpv,case_id,capture_sha256,record,output
```

Each row selects a candidate under `draft.packages[cpv].candidates[capture_sha256]`.
Use its 24-hex case ID, exact JSON basename and verbatim output. Quote
fields containing commas. The digest covers the raw file including
whitespace. A case ID can recur after normalization. Choose one exact
capture per ID. The adapter counts and skips other CPVs, requires at least
one exact part 11 match and never expands a selection to all candidates.

## Stage and inspect

```sh
out="$batch/bound-11"
python -B "$p/bind_captures.py" --captures "$batch/recaptured" \
  --draft "$batch/draft.json" --candidates "$batch/candidates.csv" \
  --work "$work" --out "$out"
```

Use a new directory under an existing private parent. Exit 2 means invalid
inputs or I/O failure. Exit 0 means a private draft was staged, possibly
with issues. Stdout reports counts. Read both gaps.json and
notice-draft.json even if the issue count is zero.

* The adapter checks the raw metadata hashes, installed target, link
  context, output and recomputed case ID. It rederives every input and
  response-file owner using review_owners.py. Unknown owners, conflicts,
  stale selected evidence, edits to review decisions and blocked RESTRICT
  tokens (fetch, mirror or bindist) stop staging. The check covers selected
  evidence only. It does not authenticate the whole batch snapshot or
  recompute release_matches.
* recipes.json and base-recipes.json are private projections for notice
  review. Target LICENSE must match the recipe and effective RESTRICT
  must be recorded. A recorded compile archive list must agree with the
  pin. Missing installed RESTRICT stays unknown. Shared owners carry
  installed terms only. Supply their attribution and texts separately
  after verifying the actual installed builds.
* extract/ holds the selected extractor results. notice-evidence.json
  joins them to the selected digests. The notice reader requires the
  key `approved` for its selection map. Each value contains only
  `input_owners`. No role or approval is granted. notice-stage/ contains
  draft attachments. Every redistribution flag in notice-draft.json stays
  false.
* gaps.json records source and capture identities, generator hints,
  missing credit or terms markers, exception notes and affected paths per
  shared owner. Path rows give target CPV, raw digest, group and exact
  path. Perl headers still lack upstream attribution. Check build-root
  guesses, generated and patched files, USE, all license choices,
  obligations and privacy independently. This step neither checks store
  objects nor runs linkers.

To reproduce [notice review](../../review-notices.md) offline, use a fresh
stage. Its optional public-part pin covers an older pilot. Use the locally
extracted texts. The standalone reviewer exits 1 for a draft with issues.

```sh
status=0
python -B "$d/review_notices.py" --captures "$batch/recaptured" \
  --recipes "$out/recipes.json" --base-recipes "$out/base-recipes.json" \
  --sources "$out/extract/sources" --evidence "$out/notice-evidence.json" \
  --out "$batch/recheck-11" > "$batch/recheck-11.json" || status=$?
test "$status" -le 1
cmp "$batch/recheck-11.json" "$out/notice-draft.json"
```

## Tests

```sh
WAVE32PART11_MIRROR=/private/full-mirror \
WAVE32PART11_PILOT=/private/gentoo-debug/recovery-20261230/w001/part-01 \
  python -B "$p/test_bind_11.py" -v
```

Omit both variables for local controls. Use the complete mirror for
the real extractor tests. The [public pilot](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01)
test also needs zstandard and GNU readelf. It validates the complete
pinned shard, then exercises the adapter with its shared paths and base
flags in an isolated test fixture. Fetchlog and genromfs are outside this
part. Public rows cannot recover original private JSON bytes or missing
installed restrictions. No test fixture establishes a private capture.
