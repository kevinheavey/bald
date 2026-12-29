# Bind wave 32 part 05 captures to draft notices

Run from the checkout root with Python 3.11+, PyArrow 17+ and zstandard
0.22+ (loaded through the ownership reviewer). Use the
[part 05 recipe](README.md) at
`2807ebcea99f541ba19cd2bdff0c390df728cc03`. Keep all work, captures, reports
and notice stages private and outside Git. Use immutable inputs throughout.

## Inputs

Use the [extractor](extract05.py) once with a fresh output directory.
The optional online step only needs anonymous access to public files.

```sh
umask 077
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave32part05
inputs=/path/to/public-inputs
batch=/path/to/private-batch
python -B "$p/extract05.py" --fetch "$inputs/cache" "$inputs/extracted"
```

For a fully offline run omit `--fetch` with a populated cache. It holds
`distfiles/HH/NAME` for all nine rows of `targets.json`, `public/SHA256SUMS`
and `public/notices/{GPL-2,GPL-3,LGPL-2.1}.txt`. Use the resulting
`extracted/` directory as both `--work` and the notice reviewer's `--sources`.
The adapter checks the pinned bytes of `targets.json`, `extracted/owners.json`
and `extracted/members.json`, then each selected upstream excerpt and license
text under `extracted/wave32part05/`. Keep the original relative paths.

In the private batch use the original, unedited [ownership draft](../../review-owners.md)
and the exact records that generated it. The layout for one target is

```text
draft.json
candidates.csv
recaptured/<category>__<pf>/effective.json
recaptured/<category>__<pf>/records/installed.json
recaptured/<category>__<pf>/records/links-bfd/<record>.json
```

Use a UTF-8 CSV with this exact header.

```csv
cpv,case_id,capture_sha256,record,output
```

Each row selects one draft candidate. Use the 24-hex case ID, SHA-256 of the
**original link JSON bytes**, record basename including `.json` and exact
output string. Quote CSV fields as needed. Multiple links per CPV are fine.
Select only one capture per case ID. Rows for other parts are ignored.
Every in-part row must bind, and at least one is required. Unlisted links
and unrelated package directories do not supply notice evidence.

## Offline staging

Use new destinations on each run. Run the reviewer only after binding succeeds.

```sh
out="$batch/bound05"
python -B "$p/bind_captures.py" --captures "$batch/recaptured" \
  --draft "$batch/draft.json" --candidates "$batch/candidates.csv" \
  --work "$inputs/extracted" --out "$out" &&
python -B "$d/review_notices.py" --captures "$batch/recaptured" \
  --recipes "$out/recipes.json" --base-recipes "$out/base-recipes.json" \
  --sources "$inputs/extracted" --evidence "$out/evidence.json" \
  --out "$batch/notice-stage05" > "$batch/notice-draft05.json"
```

Binding exits 2 on input or integrity errors. It rescans selected CPVs with
`review_owners.py`, compares the raw metadata digests, candidate details,
per-path owners and observations, and checks the recorded Portage identity.
Target `LICENSE` must match the pinned expression after stripping whitespace.
Require explicit effective `RESTRICT` and the single pinned archive basename
in compile `A`. Check `status` and `archives` too when present. Conflicting
terms, cross-target owners and `fetch`, `mirror` or `bindist` fail binding.
The whole draft snapshot includes all installed inventories. When other
CPVs are outside the selection, `batch_snapshot_checked` is false and the
adapter checks the selected evidence independently.

Exit 0 creates four private files. The recipe arrays project only the
license and restriction fields consumed by [notice review](../../review-notices.md).
Keep them separate from the packer's full recipes. In `evidence.json`,
`packages[cpv].approved` is the reviewer's required selection key. Each
entry contains only the proposed input and response-file owners. No roles
or approvals are issued. All owners have `redistributable: false`.

Inspect `gaps.json` for record identities, archive and metadata hashes,
source exceptions, member gap counts, unresolved paths and each shared
owner's uses. Missing installed `RESTRICT` stays unknown. A shared CPV needs
independent installed, source and notice evidence even if a generic text
is already staged. Null owners stay null. The reviewer exits 1 with a draft
for outstanding issues, 2 on invalid input and 0 for mechanical success.
Omit `--public-part` because it pins an older pilot. Check the original
captures, generated inputs, ownership hints, patches, member coverage and
rights independently. These steps neither verify object bytes nor replay links.

## Offline tests

```sh
BIND_05_INPUTS="$inputs" python -B "$p/test_bind_05.py" -v
WAVE32_05_CACHE="$inputs/cache" python -B "$p/test_wave32part05.py" -v
```

For the optional integration test also install GNU readelf.
In addition to `cache/`, place the complete
[public pilot](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01)
at `$inputs/part-01`. Put that dataset revision's **root** `objects.parquet`
and the [source release index](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394/sources.parquet)
beside it. The test validates the real pilot separately. Its fetchlog and
genromfs cases fall outside part 05. Temporary link fixtures exercise both
review CLIs with real extracted notices and the public glibc flags. They
provide no evidence about the private batch.
