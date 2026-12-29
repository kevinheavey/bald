# Pilot 3 target notice evidence

From the checkout root, use Python 3.11+ and curl with a fresh private
scratch directory. Omit `--fetch` for an offline rerun with a populated
cache and a new output directory.

```sh
p=scripts/gentoo-corpus/debug/pilot/part3
work=$(mktemp -d)
python3 "$p/extract_part3.py" --fetch "$work/cache" "$work/review"
git fetch origin refs/heads/codex/ready/corpus/Gentoo29Notices
git show 1a898be2fc61bfbd59a95183ca2f73542eb6def7:scripts/gentoo-corpus/debug/review_notices.py > "$work/reviewer.py"
python3 -B "$p/test_part3.py" --integration "$work/cache" "$work/reviewer.py"
```

`targets.json` projects cpv, file, size, sha256 and license from
`kheavey/gentoo-linker-corpus-sources` at
`d816a027f196fc4fa25e17e3fa50815deac0e394`, sources.parquet SHA-256
`ced4198fb5053b630111b723e75ce6d7ec3384feeafb0659679c056392441e79`.
The extractor checks the archives before reading selected regular members.
Read paths relative to root, with ! for a nested tar member. Ranges are
one-based inclusive. Each range becomes a separate original-byte excerpt
with a line suffix. Keep the manifest alongside private evidence because
the reviewer prints only basenames. The archive pins cover full members.

Generic GPL-2, LGPL-2.1 and Artistic texts come from the checksum-pinned
public debug part in extract_part3.py. That part has no LGPL-2 text.
Use the nested COPYING.LIB for afio. Read afio_license_issues_v5.txt
in the afio archive separately as historical commentary. Its reproduced
summary differs from afio.c. Inspect the current header and the actual
build flags. No version of CC BY-SA was inferred for xstow.

Merge the needed entries from `review/owners.json` under `owners`, preserving
the coordinator's separate packages and base evidence. Use `review` as
`--sources` or preserve its part3 subtree under the shared sources root.
Check effective LICENSE and obtain RESTRICT from the actual build.
The integration test uses source-index licenses and deliberately leaves
RESTRICT and capture selections unknown. It expects both issues per CPV.

Read every exceptions entry before using a draft. These are review
questions, including cases where evidence is missing. In particular the
CRWInfo README excerpts provide attribution alone. The reviewer treats
these notes as warnings. Even a mechanically complete draft needs human
review of grants, source obligations, patches, generated code and actual
linked inputs. This selection covers target evidence and selected build
context, not a full inventory of bundled build tools or base notices.
