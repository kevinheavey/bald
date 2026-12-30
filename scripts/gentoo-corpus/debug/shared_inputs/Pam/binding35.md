# Bind PAM and libxcrypt notices to private debug links

Use this supplement for installed `sys-libs/pam-1.7.2` and
`sys-libs/libxcrypt-4.5.2-r1` only. Keep captures, selections, diagnostics
and all output in private storage outside Git and public staging. Use a
completed, immutable capture tree. The binder reads local files only.

## Prepare once

From the repository root, use the [Pam extractor](README.md). The first
block needs network access for the Python environment and anonymous public
downloads. Use Bash, curl, zstd and uv. Allow about 4 GB for the mirror.

```sh
set -eu
umask 077
d=scripts/gentoo-corpus/debug
p=$d/shared_inputs/Pam
w=$(mktemp -d)
uv venv --python 3.13 "$w/venv"
py=$w/venv/bin/python
uv pip install --python "$py" duckdb==2.0.1 pyarrow==27.0.0 zstandard==0.26.0
bash "$p/fetch.sh" "$w/mirror"
```

The remaining extraction and binding work offline. For binding alone use
Python 3.11+, PyArrow 17+ and zstandard 0.22+. Transfer the complete
extractor output to the private machine along with the release object
index if generating the ownership draft there.

```sh
"$py" -B "$p/extract.py" "$w/mirror" "$w/extracted"
```

The tool pins the exact bytes of `base-recipes.json`, `ownership.json` and
`evidence.json` and checks every upstream excerpt and license text under
`sources/`. The pins come from `kheavey/gentoo-linker-corpus` revision
`74401795299e7be1654b8dd0f72a8b41ab0f639e`, pilot
`gentoo-debug/recovery-20261230/w001/part-01`, and
`kheavey/gentoo-linker-corpus-sources` revision
`d816a027f196fc4fa25e17e3fa50815deac0e394`. The pilot pins the base and
root release indexes. Neither pilot link uses either library.

## Select captures offline

Set `batch` to the private batch directory. Use the unedited
[ownership draft](../../review-owners.md). To create one, repeat
`--cpv` for every exact target CPV and use the root `objects.parquet`
verified by the extractor.

```sh
"$py" -B "$d/review_owners.py" --captures "$batch/recaptured" \
  --release-objects "$w/mirror/root/objects.parquet" \
  --cpv "$target" --out "$batch/draft.json"
```

Supply the selected links as UTF-8 CSV with this exact header.

```text
cpv,case_id,capture_sha256,record,output
```

Each row names a target, the 24-hex case ID, SHA-256 of the original
link JSON bytes, record basename including `.json`, and verbatim output.
Use lower-case hex and CSV quoting. Each row must agree with a draft
candidate and a fresh `review_owners.candidate` calculation. The binder
checks the exact target, GNU link, working directory, arguments for
response files, the output argument when no response file is involved,
input hashes, ownership suggestions and observations.
It rejects duplicate selections, repeated input paths, ambiguous raw
records and changed snapshots. The global snapshot hash covers every
installed inventory. When the CSV covers fewer targets than the draft,
only selected targets are rechecked and the report flags that limit.
A recorded top-level response file must match its `@file` argument.
Check response file expansion separately in the capture environment.

Under `recaptured/category__pf/` supply `effective.json`,
`records/installed.json` and `records/links-bfd/*.json`. A recorded
`status` must show success. Missing build status and missing compiler
flags produce warnings. Recorded target C and C++ flags must end with effective
`-O0` and full debug information. The installed providers have their own
build flags. A present `store/` or explicit shared `--store DIR` requires
matching `HH/SHA256.zst` files under the store, where HH is the digest's
first two hex digits. The binder checks complete Zstandard frames and
hashes their decoded bytes.
With no store it checks the recorded hashes and sizes, sets
`store_checked` to false and warns for each affected supplement.

```sh
status=0
"$py" -B "$p/bind35.py" --work "$w/extracted" --captures "$batch/recaptured" \
  --draft "$batch/draft.json" --candidates "$batch/candidates.csv" \
  --out "$w/bound" || status=$?
test "$status" -le 1
"$py" -m json.tool "$w/bound/gaps.json"
```

## Interpret the result

* Exit 0 means at least one owner matched and no relevant owner was withheld.
  Other owners, unresolved inputs and manual review remain separate.
* Exit 1 retains the report and any independent matches. A single unsupported
  or conflicting use anywhere in the selection withholds the entire affected
  CPV. The reviewer applies each owner's evidence to every use. An empty
  match set also returns 1.
* Exit 2 rejects malformed, stale or tampered inputs and I/O failures.
  Supply a fresh output directory on every run.

`gaps.json` records the pins, draft and selection hashes, per-target metadata
hashes, build differences and per-owner observations by capture, group and
zero-based index. Use `supplement_sha256` to check the filtered outputs.
`extractor_sha256` covers the complete input set. Each match requires
the installed claim, exact path, resolved name, ordered symlinks, size,
SHA-256 and release match. Preserve double slashes and GCC traversal
components. No response file is among
the 13 pinned shared-library paths. A different version, a copied object
or another ABI cannot inherit coverage by name or digest. An unresolved
VDB claim for one of these packages can still block that owner's supplement.

The installed recipe flags including BINPKGMD5, LICENSE, USE, CFLAGS,
CXXFLAGS and INHERITED must match literally. The binder also compares
SLOT, BUILD_ID and BUILD_TIME from the same base tar. When present,
CHOST, repository, EAPI, IUSE, KEYWORDS, LDFLAGS and any recorded ebuild,
environment and CONTENTS hashes must agree. Neither installed build
has FFLAGS. PAM's VDB omits RESTRICT. For that exact build the saved
environment supplies the explicit empty expression. The missing private
field stays visible. Libxcrypt requires
`test`. A null, conflicting or blocked value cannot match.

For [notice review](../../review-notices.md), merge only the matched
`evidence.json` owner entries and corresponding `base-recipes.json` rows
into a separate review copy for the same selected captures. Retain the
extractor's `sources/` paths and hashes under the combined `--sources`
root. Omit `--public-part` because it pins a different pilot. The empty
`packages` map supplies no selections. Provide independent target evidence,
other base owners and reviewed path mappings. Every supplement keeps
`redistributable` false.

Review the [upstream caveats](README.md), private build history, any missing
fields and unchecked bytes, linked units, patches, exceptions, attribution
and corresponding-source obligations. The join cannot authenticate a
private snapshot, certify a replay or grant permission to redistribute.

## Reproduce the checks

Run the small fixtures alone or set `PAM_MIRROR` for the pinned extraction,
independent VDB path checks, all 13 spellings, both review CLIs and the
mixed-ABI negative case. Root case `688f0673f13b2635cdf79e52` reads both
libcrypt variants. The nonshared `/usr/lib/libcrypt.so` with SHA-256
starting `a24274b7` withholds libxcrypt while PAM still matches. That
32-bit file also belongs to the pinned libxcrypt build. Its installed
owner and release digest alone would give a false match.

```sh
"$py" -B "$p/test_bind35_Pam.py"
PAM_MIRROR="$w/mirror" "$py" -B "$p/test_bind35_Pam.py"
```

For all tests also fetch the public tables, recipes, provenance and
19 MB debug object pack while online. `PAM_DEBUG_LINKS` enables these
checks. The tests verify both manifests and the consumed files offline.

```sh
base=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug
mkdir -p "$w/links/data"
for f in packages.parquet invocations.parquet; do
  curl -qfsSL "$base/recovery-20261230/w001/part-01/$f" -o "$w/mirror/pilot/$f"
done
for f in SHA256SUMS packages.parquet invocations.parquet objects.parquet \
         recipes.json provenance.json data/pack-00000.tar; do
  curl -qfsSL "$base/recovery-20261229-b/w009/part-02/$f" -o "$w/links/$f"
done
PAM_MIRROR="$w/mirror" PAM_DEBUG_LINKS="$w/links" "$py" -B "$p/test_bind35_Pam.py" -v
```

The two pilot cases yield zero matches. In the second shard five fcron
links and three policycoreutils links give 11 PAM and five libxcrypt
inputs. The tests read these objects directly from the debug pack and
check the installed ebuild hashes, licenses, USE and archive pins against
the extracted recipes. Sharing is counted at the root release level.
The tests reconstruct local capture envelopes from public rows
and base records, retain the original case IDs and use fresh raw JSON
digests. They exercise no original private captures or approval decisions.
