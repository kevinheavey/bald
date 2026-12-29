# Wave 32 part 09 private target evidence

Run from the repository root with Python 3.11+ and curl. Keep the cache,
review output and draft outside Git. Use a new output directory each time.

```sh
p=scripts/gentoo-corpus/debug/pilot/wave32part09
work=$(mktemp -d)
python3 -B "$p/extract09.py" --fetch "$work/cache" "$work/review"
WAVE32PART09_CACHE="$work/cache" python3 -B "$p/test_wave32part09.py" -v
```

Omit `--fetch` for offline use. The integration test rebuilds from cache,
checks the private evidence digest and stages all owners via review_notices
with synthetic recipe rows. Expect exactly two open issues per target
(no selected records and unknown RESTRICT). All redistribution flags stay false.

## Provenance

The nine CPV, file, size, SHA-256 and license tuples in targets.json came from
`kheavey/gentoo-linker-corpus-sources` at
`d816a027f196fc4fa25e17e3fa50815deac0e394`, sources.parquet SHA-256
`ced4198fb5053b630111b723e75ce6d7ec3384feeafb0659679c056392441e79`.
The extractor reuses pilot/part2 for release checksums and Gentoo Manifest
size, BLAKE2B and SHA512 checks on archives, ebuilds and AUX patches.
It checks the literal ebuild LICENSE. Each members_sha256 pins Python's
`json.dumps(full_path_to_sha256, sort_keys=True).encode()` for every regular
member including the root prefix. Links are skipped. No archive code runs.

Generic BSD, GPL-2 and LGPL-2.1 come from the pinned SHA256SUMS of
`kheavey/gentoo-linker-corpus` revision
`74401795299e7be1654b8dd0f72a8b41ab0f639e` under
`gentoo-debug/recovery-20261230/w001/part-01`. Other texts come from
gentoo/licenses. Pass these files locally since review_notices pins an older
public part. Additional texts are comparisons only. In particular Gentoo's
curl text dated 2020 cannot establish the 1998–2013 header's exact terms.

## Reading the private output

Use review/evidence.json and review/sources together. Keep archives[cpv].members
for full hashes, paths, excerpt mappings and per-file gaps. Each upstream
entry pins the actual bytes. Numeric ranges are one-based inclusive lines.
`bytes-A-B` denotes a zero-based slice excluding B. The scan retains matching
C-style comments in native sources, headers, QPP and lexer/parser inputs,
plus selected documents, banners and build exceptions. Review the original
paths because the reviewer prints only basenames.

The nine archives yielded 3,629 regular files and 1,712 selections from
1,653 files. The comment scan flagged 115 files for grant checks and 111 for
attribution checks, with overlap. These flags describe missing markers in
comments even where separate context was selected. Of nine extra marker
hits, five are banners in context, two are procmail permission messages
and two describe files written by olsrd. The 1,893 outside-scan files include
scripts, Qore modules, Java, tests, documentation and build inputs.
An empty gap list does not establish completeness. Inspect every review
note in targets.json and confirm which files and generated code contributed.

A scratch check applied all 13 patches in ebuild order with GNU patch 2.8
and -p1, including both conditional procmail patches. All selected bytes
were still present in their respective members. This omits ebuild edits,
deletions, regeneration and compilation. In particular wol drops intl
and lib/getopt.h. Verify actual USE flags and generated skeletons separately.

Merge only matching owners and the wave32part09 source subtree into private
review inputs. Supply real packages, base owners, effective LICENSE and
RESTRICT separately. Check linked inputs, contact details, alternative
terms, exception scope and corresponding sources before any release decision.
