# Join selected links to TerminalBase ncurses evidence

Run offline in a trusted Bald checkout with Python 3.11+, PyArrow 17+
and zstandard 0.22+. Keep the immutable batch, extractor output, reports
and diagnostics private and outside Git. The only possible supplement is
for the installed owner `sys-libs/ncurses-6.5_p20251220`. Selecting a link
for inspection makes no ownership, role or redistribution decision.

## Inputs

Use the unmodified stage from [terminal_base.py](README.md). Its
`base-evidence.json` must match [evidence.json](evidence.json) byte for byte
(SHA-256 `19089b17446fd1a2c72f57f6d53167e4e9cb73dfa75c83c6d3ffb3c551cca924`).
That digest binds the recipe array hash, both manifest hashes, source
index, installed base, input examples and notice references. Keep
`base-recipes.json`, `notices/MIT.txt` and `upstream/ncurses-6.5/COPYING`
at their original relative paths. The generic MIT template has placeholders.
The patched COPYING carries the actual credits and the name-use clause.

Use the original [ownership draft](../../review-owners.md), before editing
any decisions. For each selected target the capture root must contain
`CATEGORY__PF/effective.json`, `records/installed.json` and the selected
`records/links-bfd/*.json` under that package directory. Preserve all raw
bytes. A present `status` must record success.

Use the same UTF-8 selection CSV as the wave 32 bindings. The exact header is

```csv
cpv,case_id,capture_sha256,record,output
```

For each chosen link use the **target** CPV and one entry in
`packages[cpv].candidates`. The key is the lowercase SHA-256 of the original
JSON. Copy its 24-hex case ID, record basename and output verbatim, quoting
commas. Include only selected rows. A repeated raw digest or package
filename is an error. Distinct raw captures can share a canonical case ID.
The report flags this for review.

```sh
umask 077
d=scripts/gentoo-corpus/debug
p=$d/shared_inputs/TerminalBase
python3 -B "$p/bind35.py" --work "$stage" --base-tar "$base_tar" \
  --captures "$batch/recaptured" --draft "$batch/draft.json" \
  --candidates "$batch/candidates.csv" --out "$private/bound35"
```

Use a new output directory under an existing private parent.

* Without `--base-tar`, only the two exact sibling path tuples in the
  pinned evidence qualify. The path spelling, real path, ordered symlinks,
  size and SHA-256 must all agree. The sibling case ID supplies no private
  identity.
* With `--base-tar`, supply the uncompressed pinned runtime. The
  [path checker](../../owner-paths.md) resolves guest paths inside the
  verified tar, including aliases and other libraries such as libncursesw.
  It checks object and link claims, CONTENTS, size and SHA-256. Nothing
  from the guest is executed or extracted.
* When a per-target `store/` exists, the join also decompresses each
  matched `HH/SHA256.zst` and checks the original bytes. For a shared store
  pass `--store "$store"`. A missing or damaged object in a supplied or
  detected store is an error. With no store the report explicitly limits
  the match to recorded input metadata against pinned evidence.

## Read the private result

The join rehashes installed and effective metadata and every selected raw
record. It checks the target, GNU link, output and ordered response paths
and recomputes the complete ownership candidate, including its case ID.
The draft checksum is recomputed when all draft targets are represented.
Only selected records are checked against raw bytes. A partial selection
leaves `snapshot_checked` false.

Every selected ncurses use needs an unambiguous installed claim. The exact
recipe flags include BINPKGMD5, both compiler flags, INHERITED, MIT LICENSE
and the installed USE string with tinfo. The installed RESTRICT is literally
`test test`. The saved environment has one `test` token. A missing or
different VDB value blocks this join. Additional build identifiers and
ebuild, environment or CONTENTS hashes are compared when recorded.
Inspect `targets` for missing, different and unrecorded fields.
The private collector normally lacks those three SHA-256s.

| Exit | Result |
| --- | --- |
| 0 | `evidence.json` contains the ncurses entry under `owners`. Review is still required. |
| 1 | No qualifying use or a conflict. The entire owner entry is withheld, even if another input matched. |
| 2 | Invalid pins, records, draft, selection, store or I/O. No new report is installed. |

Read `gaps.json` on both 0 and 1. It identifies the pins, selection, draft,
target metadata, individual path matches, uncovered paths grouped by owner,
blocking issues and remaining gaps. Input locations are
`[target, capture_sha256, group, zero_based_index, original_path]`.
Verify the observations and any duplicate links before using the result.

For [review_notices.py](../../review-notices.md), merge only the verified
`owners` entry into a separate private evidence file for the same selection.
Check for conflicts first. Supply the independently reviewed packages map,
all other owners, the matching recipe rows and notice files. Preserve both
verified paths under `--sources`. Omit `--public-part` to test the explicit
texts without fallback. The adapter never produces a packages map or
approval. The join cannot authenticate capture history, prove release
membership, replay links or patches, check response expansion, establish
complete per-file attribution or decide rights.

## Reproduce the checks

```sh
python3 -B "$p/test_bind35_TerminalBase.py" -v
BIND35_TERMINALBASE="$fixture" python3 -B "$p/test_bind35_TerminalBase.py" -v
```

The first command uses small temporary controls. For the second, also
install GNU readelf and zstd. Prepare these public inputs separately and
take them offline. Use
[kheavey/gentoo-linker-corpus](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e)
at `74401795299e7be1654b8dd0f72a8b41ab0f639e`.

| Under `$fixture` | Local copy |
| --- | --- |
| `pilot/` | Complete `gentoo-debug/recovery-20261230/w001/part-01` |
| `pool/` | Complete `gentoo-debug/recovery-20261229-b/w001/part-01` |
| `objects.parquet` | Dataset root release index |
| `root/sources.parquet` | [Source index](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394/sources.parquet) at `d816a027f196fc4fa25e17e3fa50815deac0e394` |
| `base.tar`, `stage/` | Runtime and [extractor output](README.md) using the 85 verified Gentoo distfiles |

The test validates both shards and their release indexes. It rebuilds
temporary capture-shaped fixtures from the public rows and runtime, runs
both reviewers and compares the two path checks. Neither pilot link nor
the sibling zlib example qualifies. Only sibling aylet case
`3b662ed19110aa06fa522e85` uses libncurses.so and libtinfo.so. The
source index has no row for this CPV. Public reconstruction cannot recover
private raw bytes or attest to a private build.
