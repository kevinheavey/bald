# Bind wave 32 part 03 notices to captures

Use Python 3.11+ with PyArrow 17+ and zstandard 0.22+ installed. The
ownership reviewer imports both through the dataset tools. Run offline
from the checkout root. Keep inputs immutable and outputs private outside
Git. Binding needs no token, network, object store, linker or rebuild.

## Inputs

`--work` is the **output** of [the extractor](README.md) at
`99d7bd909fcfa174e3c356faa61285eba40daa5c`. Keep its original
`evidence.json` (SHA-256
`e4b9bc0f3856ac2272da5ab9409cea8d4b91e9fe8bb0167f647ad2707d5db001`)
and `sources/wave32part03/` together. This pins all nine targets, excerpts,
license texts, exceptions and archive hashes from the following inputs.

* `kheavey/gentoo-linker-corpus-sources@d816a027f196fc4fa25e17e3fa50815deac0e394`
* `kheavey/gentoo-linker-corpus@74401795299e7be1654b8dd0f72a8b41ab0f639e`,
  `gentoo-debug/recovery-20261230/w001/part-01`
* The separately pinned Linux syscall note described in the extractor guide.

Use the original [ownership draft](../../review-owners.md) before editing
any roles or decisions. Set `private` to the local batch directory. A typical
layout is

```text
$private/
  cache/                         populated extractor cache, including part/
  review/                        --work
    evidence.json
    sources/wave32part03/...
  recaptured/                    --captures
    <category>__<pf>/
      effective.json
      records/installed.json
      records/links-bfd/<record>
  owners.json                    --draft
  candidates.csv                 --candidates
```

The UTF-8 CSV header must be exactly

```csv
cpv,case_id,capture_sha256,record,output
```

Select one row per wanted raw link. Copy the exact CPV, 24-hex case ID,
lowercase raw SHA-256 (the draft candidate key), JSON basename and output
spelling. Quote commas as CSV. A mixed batch may include other targets and
the draft may contain more links. Only rows for this part are bound. At
least one must match. Repeated digests fail. Different captures can share
a case ID. Resolve those duplicates before any later approval.

## Offline staging

If the extractor output is already present, skip its command. Otherwise use
the prefilled cache from the extractor guide. Use fresh destinations.

```sh
umask 077
debug=scripts/gentoo-corpus/debug
p=$debug/pilot/wave32part03
python3 -B "$p/extract_wave32part03.py" "$private/cache" "$private/review"
out=$private/bound03
python3 -B "$p/bind_captures.py" --captures "$private/recaptured" \
  --draft "$private/owners.json" --candidates "$private/candidates.csv" \
  --work "$private/review" --out "$out"
```

Exit 2 rejects invalid evidence or an existing destination. Exit 1 writes a
private draft with notice issues, expected for uncovered shared owners.
Exit 0 means the mechanical notice review had no issues. **Neither outcome
grants redistribution rights.** Inspect `gaps.json` and `draft.json` in both
cases. `stage/` contains the resulting notice files. Reproduce that step
independently with a fresh directory and the same inputs.

```sh
python3 -B "$debug/review_notices.py" --captures "$private/recaptured" \
  --recipes "$out/recipes.json" --base-recipes "$out/base-recipes.json" \
  --sources "$private/review/sources" --evidence "$out/evidence.json" \
  --out "$private/check03" > "$private/check03-draft.json"
```

The reviewer pins an older `--public-part`. Omit it and use the explicit
hashed texts. The recipe arrays here are notice inputs only. The reviewer's
required `packages[cpv].approved` map carries only selected digests and path
owners, without roles or attestations. Keep the whole directory private.

The adapter checks each selected package's installed and effective hashes,
the exact link bytes, GNU link identity, inputs and response files. It reruns
the draft resolver and compares owner observations. Effective LICENSE must
match the pinned expression after stripping whitespace. A captured `A` must
include the pinned archive once. Check missing lists and any additional
archives in `gaps.json` separately. Missing RESTRICT stays unknown. Never
infer an empty value from a public recipe. Shared owners need separate installed
notice evidence. Their gap entries give target, raw digest, group and path.
Resolve nulls and generator hints, review build-root ownership, unselected
source members, exception notes and actual linked code. The adapter does
not attest the full batch snapshot, source-to-object correspondence, object
bytes, host scans or replay.

## Offline tests

Run the first command without environment variables for small fixtures.
For full coverage also supply the extractor cache, the complete public part
above and the **root** release `objects.parquet` from that dataset revision.
The pilot test uses the repository's local fetcher and the `zstd` command.

```sh
python3 -B "$p/test_bind_03.py" -v
WAVE32PART03_CACHE="$private/cache" CAPTURE03_PART="$private/cache/part" \
  CAPTURE03_OBJECTS="$private/release/objects.parquet" \
  python3 -B "$p/test_bind_03.py" -v
```

The public fetchlog and genromfs rows exercise record and owner checks and
mixed-batch exclusion. Reconstructed replay records lack the private raw
hashes. Temporary part 03 link fixtures exercise the join against real pinned
source bytes. They provide no evidence about a private build.
