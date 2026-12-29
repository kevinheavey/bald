# Wave 30 part 5 target notices

From the repository root use Python 3.11+ and curl. Keep the scratch
directory private. Omit `--fetch` with a populated cache and fresh output.

```sh
p=scripts/gentoo-corpus/debug/pilot/wave30part5
work=$(mktemp -d)
python3 -B "$p/extract_wave30part5.py" --fetch "$work/cache" "$work/review"
python3 -B "$p/test_wave30part5.py" --integration "$work/cache"
```

The first five fields of each target are the exact rows for these CPVs in
`kheavey/gentoo-linker-corpus-sources` at
`d816a027f196fc4fa25e17e3fa50815deac0e394`, sources.parquet SHA-256
`ced4198fb5053b630111b723e75ce6d7ec3384feeafb0659679c056392441e79`.
The part 3 loader checks size and SHA-256 before reading each tar.
Join root and member with a slash. Each space-separated range selects
original bytes on inclusive one-based lines and gives the output its
`.Lfirst-last` suffix. Whole files retain their names. Keep targets.json
for provenance because the reviewer renders basenames only.

Public texts use the pinned SHA256SUMS from `kheavey/gentoo-linker-corpus`
at `74401795299e7be1654b8dd0f72a8b41ab0f639e` under
`gentoo-debug/recovery-20261230/w001/part-01`. LGPL-2 comes from
liblockfile's licenses/LGPL-2. Check for conflicting text digests when
merging. Use explicit texts without passing this part to the older
`review_notices.py --public-part` pin.

Merge only the needed `owners` entries from review/owners.json, preserving
the wave30part5 subtree under the coordinator's private sources directory.
Follow ../../review-notices.md with actual recipes, selected records,
input and response owners, and separate base evidence. Verify effective
LICENSE and installed RESTRICT. The integration test uses index licenses
and no selections, expects both gaps per target, and checks byte identity
across two extractions, archive provenance and staged notices.

Read every target's exceptions before review. In particular, withhold the
three restricted oto tables, identify Wine terms for libdbx and resolve
component-specific grants in liblockfile and passt. Generic BSD does not
replace the upstream notices. Inspect helper exceptions separately from
the code they build. This selection includes build context and optional
implementations. Confirm which sources, patches and generated outputs
actually entered the captures, including these cases.

* Compare the 54 GNU Prolog WAM compiler and source banners with their
  sibling PL inputs. Inspect bootstrap paths before release. Check
  wam_archi.def, pl_config.c and generated headers against the rebuild.
* Check passt seccomp.sh inputs for each enabled executable. For sandbox
  compare scripts/gen_*.awk, libsandbox/symbols.h.in and sb_nr.h.in with
  actual libc symbols, architecture and generated headers.
* Review regenerated Autotools files and corresponding source obligations
  separately. This selection does not inventory all build tools, patches,
  documentation, tests, installed data or transitive dependencies.

All outputs are private drafts. Review attribution contacts and embedded
paths, source availability and permissions independently.
