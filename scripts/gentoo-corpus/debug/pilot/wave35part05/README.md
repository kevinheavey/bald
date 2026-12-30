# Wave 35 part 05 private target notices

Run from the checkout root with Python 3.11+, PyArrow 17+ and curl. Use
trusted private scratch outside Git. Each output directory must be new.
Only `--fetch` permits downloads. It fills missing cache entries from the
two anonymous dataset revisions below. A corrupt entry fails verification
even with `--fetch`.

```sh
set -eu
umask 077
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave35part05
work=$(mktemp -d)
python3 -B "$p/extract.py" --fetch "$work/cache" "$work/fetched"
python3 -B "$p/extract.py" "$work/cache" "$work/offline"
diff -qr "$work/fetched" "$work/offline"
python3 -B "$p/test_wave35part05.py" "$work/cache" -v
```

To stage the full recipe files and archives privately from the same cache,
use the [source worker](../../sources.md). This also runs its static
restriction screen. Neither script evaluates ebuilds or builds packages.

```sh
python3 -B "$d/sources.py" --offline --cache "$work/cache" --out "$work/stage" \
  app-office/homebank-5.9.7 dev-util/editorconfig-geany-0.2.1 \
  media-gfx/sane-backends-1.3.1-r2 media-sound/qtractor-1.6.0 \
  x11-wm/windowmaker-0.96.0-r1
```

## Pins and checks

- `kheavey/gentoo-linker-corpus-sources` at
  `d816a027f196fc4fa25e17e3fa50815deac0e394` has SHA256SUMS digest
  `4a59b7efeca172f5aa8ed7882ae812cd8c213084ab82fc4decba748fa8b1e7f3`.
  The cache mirrors the release below that revision. The source worker
  verifies both Parquet indexes and every fetched file. The extractor
  checks each configuration's ebuild path, hash and distfile list, one
  literal LICENSE assignment and each CPV-specific source row. It checks
  size, BLAKE2B and SHA512 in the package Manifest for DIST, EBUILD,
  AUX and MISC. This covers 5 ebuilds, 13 auxiliary files, 5 metadata
  files and 6 distfiles. The 5 Manifests themselves are SHA-256 pinned.
- `kheavey/gentoo-linker-corpus` at
  `74401795299e7be1654b8dd0f72a8b41ab0f639e`, part
  `gentoo-debug/recovery-20261230/w001/part-01`, has SHA256SUMS digest
  `a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd`.
  The cache includes this part under its revision. Its two recipe arrays
  have no assigned CPV. Its targets are fetchlog and genromfs. Its BSD,
  GPL-2, GPL-3, ISC and LGPL-2.1 notices match the Gentoo texts byte for
  byte. The extractor verifies all five comparisons on each run.

| CPV or archive | Ebuild LICENSE | USE rows | Regular files | Selected files | Excerpts | Unselected code |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| app-office/homebank-5.9.7 | GPL-2 | 1 | 766 | 368 | 442 | 1 |
| dev-util/editorconfig-geany-0.2.1 | GPL-2+ | 1 | 14 | 4 | 4 | 0 |
| media-gfx/sane-backends-1.3.1-r2 | GPL-2 public-domain | 2 | 1198 | 774 | 954 | 31 |
| media-sound/qtractor-1.6.0 | GPL-2 | 2 | 922 | 665 | 682 | 63 |
| x11-wm/windowmaker-0.96.0-r1 | GPL-2 | 1 | 915 | 429 | 470 | 74 |
| WindowMaker-extra-0.1 (same CPV) | GPL-2 | same row | 103 | 14 | 14 | 0 |

The two SANE rows differ only by `test`, as do the two Qtractor rows.
The 2,566 archive excerpts include whole files. The owner entries also
carry five Gentoo ebuild headers and two SANE auxiliary credits.

## Evidence and review

- `targets.json` pins each archive, the inventory of **all** regular
  members and the excerpt inventory. For each inventory the pin is the
  SHA-256 of Python `json.dumps(mapping, sort_keys=True).encode()`. The
  first map takes root-relative paths to full member SHA-256 hex digests.
  The second takes selected paths to maps of span to excerpt SHA-256.
  The extractor reads in tar order without unpacking. It rejects links,
  special files, duplicate names, unsafe paths and unexpected roots.
- Explicit ranges take precedence. Keys are `all`, inclusive one-based
  line ranges, or `Bstart-end.Field` for text fields in PNG and TIFF
  metadata. Byte offsets are zero-based with an exclusive end. Spaces
  separate multiple ranges and multiple filenames. Other selections use
  the first marked code comment starting in the first ten lines, Qt form
  credits, SVG rights metadata or gettext headers.
  The pins cover both methods. The tests independently reslice original
  bytes with line endings intact, including mid-file exceptions.
- `OUT/members.json` records the USE sets, tree and archive hashes, source
  paths and ranges. `unselected` covers C, C++, Objective-C++, Java,
  headers, header templates and Qt forms by suffix. `no_terms_marker`
  and `no_credit_marker` flag missing keywords in selected code excerpts.
  These are review queues. A credit alone gives no grant. Inspect other
  files, including assets, using the complete member inventory.
- Use `OUT/owners.json` with `--evidence` and `OUT/sources` with
  `--sources` in [review_notices.py](../../review-notices.md). Each
  upstream basename preserves its source root and path with `__` for
  slashes and `.Lfirst-last` or `.Bstart-end.Field` for slices.
  Generic texts are local.
  Omit `--public-part` because that reviewer pins a different pilot.
  Additional texts support comparison and do not settle the applicable
  terms. The private `exceptions` notes in each owner describe open checks.
- The test uses synthetic effective LICENSE rows, an empty base and no
  captures. Expect exactly “no selected records” and “unknown RESTRICT”
  per CPV, `review_required` true and every `redistributable` false.
  The empty packages map makes no selections or approvals. Keep the cache,
  generated notices, contacts, audit and draft out of Git.

## Checks before any redistribution

Match the actual capture, effective LICENSE and RESTRICT, architecture,
USE, selected objects, archive members, headers, generated sources,
response files and every installed or transitive owner. Keep copyrights,
disclaimers, dated change notices and the applicable license versions.
For covered objects, arrange compliant delivery of complete corresponding
source, including preferred editable inputs, local patches, interface
definitions and scripts controlling compilation and installation. Check
GPLv2 section 3 or GPLv3 section 6 as applicable, including any required
installation information. Check Library and Lesser GPL relinking, library
source and modification rights separately. A cache digest or URL alone
does not establish delivery. Withhold unresolved inputs and their cases.

- **HomeBank** has GPL-2-or-later banners across the 137 C files and
  headers. Check the profterm, Win32, Nemo and other borrowed code, the
  `ofx` dependency, 55 translation headers and artwork. AppStream metadata
  says CC0. The budget SVG cites both CC BY-SA 2.0 and CC BY 2.0.
  Six PNGs credit Nathan M. Willard. The folder PNG credits Lapo
  Calamandrei and a design by Jakub Steiner.
- **EditorConfig Geany** has distinct team dates in its sole C file,
  Makefile and Debian copyright file. Preserve the packaging credit and
  account for the ebuild's Makefile substitutions and plugin dependencies.
- **SANE** gives precedence to individual files. The audit records literal
  exception markers in 379 code files, 378 with submission language and
  376 with modification language. Check both Avision files and `st400.c`.
  Four Xerox MFP files give only a reference. The public-domain standard
  and conditional header notices have different scopes. Genesys removed
  its exception. Both rows enable eSCL for the native ABI. Its 14 files
  say GPL-3-or-later, and the conditional list in `backend/Makefile.am`
  names 13, omitting `escl_mupdf.c`. Verify actual combinations with
  GPL-2-only code. The tests flag 28 files with v2 wording that lack
  the usual later-version clause. Resolve CUPS and Apple references,
  IJG documentation, Powell object identifiers, LGPL replacements and
  unmarked files.
  Preserve all four Gentoo patches, Autotools, pixma and udev inputs.
- **Qtractor** requires resolution of the 2024 prior-written-agreement
  restriction in `src/vst3/base/source/hexbinary.h` against three 2025
  MIT component licenses. Check the archive as well as SDK paths in the
  app and plugin scanner. Preserve the Penner BSD conditions starting at
  line 1043 of `qtractorClip.cpp`. Check CLAP, LV2, VeSTige, MiniBPM,
  SoundTouch, Qt-derived ZIP code and embedded resources separately.
- **Window Maker** has Library GPL v2 copies for wrlib and wmlib and
  conflicting WINGs guidance. Preserve both ISC fallbacks and Netpbm's
  documentation condition. Trace the GPL header `wrlib/wr_i18n.h` and
  Library GPL header `util/common.h`. The Catalan WINGs credit comes from
  `ca.po`, skipping its non-UTF-8 duplicate in `WINGs/po/README`.
  Match artwork to the exact WTFPL v1 list. All 36 filenames in that
  list resolve uniquely.
  `WPrefs.tiff` also has a description crediting largo. Resolve the
  conflict and check the postal address in the license before publication.
  The LIBTIFF software tag in `ergonomic.tiff` credits the tool. Check both
  Gentoo build paths. The separate extras archive has empty AUTHORS and
  needs individual icon and theme attribution.
