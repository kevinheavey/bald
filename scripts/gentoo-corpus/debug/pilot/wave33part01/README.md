# Wave 33 part 01 private target notices

Run from the repository root with Python 3.11+ and curl. Keep the cache,
evidence, excerpts and reviewer output in private scratch. Use a new
output directory each time.

```sh
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave33part01
work=$(mktemp -d)
export WAVE33PART01_CACHE="$work/cache/d816a027f196fc4fa25e17e3fa50815deac0e394"
python3 -B "$p/extract_wave33part01.py" --fetch "$WAVE33PART01_CACHE" "$work/review"
python3 -B "$p/extract_wave33part01.py" "$WAVE33PART01_CACHE" "$work/repeat"
diff -qr "$work/review" "$work/repeat"

# Optional independent index check using uv and PyArrow
cpvs=$(python3 -c 'import json, sys; print(*json.load(sys.stdin))' < "$p/targets.json")
export WAVE33PART01_STAGED="$work/staged"
uv run --script "$d/sources.py" --cache "$work/cache" --out "$WAVE33PART01_STAGED" $cpvs

python3 -B "$p/test_wave33part01.py" -v
```

## Evidence

All nine CPV, file, size, SHA-256 and LICENSE tuples match
[sources.parquet](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394)
(`ced4198fb5053b630111b723e75ce6d7ec3384feeafb0659679c056392441e79`).
The nine indexed configurations vary by `imagemagick` for xine-lib and
`test` for GPSBabel. None of these CPVs appears in the target or base recipes
of the [public pilot](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01).
The extractor verifies both pinned checksum lists and every file read.
BSD, GPL-2, GPL-3, ISC and LGPL-2.1 from the pilot match the source
snapshot's Gentoo texts. BSD-4, LGPL-2, MIT, ZLIB and gsm come from
`gentoo/licenses`. Additional texts are candidates for comparison.

Pilot 2 checks Gentoo Manifest sizes, BLAKE2B and SHA512 for the selected
DIST, EBUILD, AUX and MISC files. The ebuild LICENSE must match literally.
Each `inventory_sha256` hashes the UTF-8 sequence of `sha256  name\n`
lines sorted by full member name, with two spaces after the lowercase
hex digest. FAM checks the outer and inner tar separately and treats the
decompressed Debian diff as one file. The extractor never runs ebuilds or
upstream code.

In `review/evidence.json`, `archives[cpv][file].members` covers 4,433
entries and `gentoo[cpv]` covers 39 files relative to the package directory.
Join each `excerpts` digest to `owners[cpv].upstream`. The 2,112 source
and 10 Gentoo selections share 1,808 distinct per-owner files.
`members` in targets.json overrides scanning with whole files (`all`) or
inclusive one-based line ranges. Preserve bytes and line endings, including
non-UTF-8 eblook manuals, FAAD2 mdct.c and blinkentools AUTHORS.

For the suffixes in `TRACKED`, the scanner selects marked comment blocks
starting in the first 40 lines. M4 and Makefile.in use leading `#` and
`dnl` comments. Check each `gap` against the prepared tree. 308 entries
lack a selection, 127 have no terms marker and seven have no credit
marker. Another 1,361 are inventory only and 779 are under GPSBabel
exclusions. The Gentoo map flags 15 patches without selected notices and
two with credit only. These signals can miss inline or partial grants.
An entry without a gap still needs review.

## Matching to a build

Read each target's `review` in targets.json. A separate scratch check applied
39 patch steps in ebuild order with GNU patch `-p1 --fuzz=0`, including
13 offset hunks. FAM applied the Debian diff, converted patch 10 to LF, fixed
patch 15's header, then applied 20 Debian and four remaining Gentoo patches.
The three new monitor file banners match the diff after removing its two
addition prefixes. Among compared passages, eblook's configure header
changed from Autoconf 2.58 to 2.69 and the two Japanese manual passages
changed from EUC-JP to UTF-8. The recipe retains original and diff bytes.
Recheck generated files after eautoreconf, elibtoolize and other build edits.

* **FAM** Match the GPL daemon and LGPL library and public header separately
  by ABI. Check the SGI patent language and selected monitor implementation.
* **eblook** Inspect the compiled getopt paths and LIBOBJS. Compare
  AC_FUNC_MEMCMP and AC_REPLACE_FUNCS with the advertising clause still
  in memcmp.c and strdup.c and Debian's removal statement.
* **icoutils** Resolve Gentoo GPL-2 against GPLv3 COPYING, v3+ C tools and
  v2+ Perl scripts. Check the unmarked inline wrappers and gnulib exceptions.
* **xine-lib** GSM and Nosefart default on in m4/decoders.m4. Recover the
  referenced GSM COPYRIGHT and check fmopl.c. Trace plugin switches,
  external dvdnav and remaining local includes. Verify FAAD2's section 2c
  wording, the missing full SGI Free B 1.1 text and Bison output exception
  separately. Keep the xine-list manual and gettext helper notices distinct.
* **DIN** Check the MT19937 and tokenizer origins, missing local grants
  and all-rights-reserved factory fonts. Review the author's request about
  Windows and Mac binaries in README and the historical CHANGELOG alongside
  the GPL text. The indexed Linux configuration uses ALSA.
* **blinkentools** b2gif aliases b2b. Check whether oldtools pulled in
  gif-save.c, the Koblas documentation condition and HDL image credits.
* **GPSBabel** Trace static strptime, JEEPS and the gpsd and geoid data
  credits. The ebuild removes bundled shapelib and zlib. Neither indexed
  row enables `gui` or `doc`. The doc-only gpsbabel.org-style3.css appears
  in the Manifest and is absent from this source release.

Copy `review/sources/wave33part01` under the shared `--sources` root.
Merge only matching owners per [review-notices.md](../../review-notices.md).
Omit `--public-part` because the reviewer pins an older revision. Synthetic
LICENSE-only recipes give exactly seven unknown RESTRICT and seven missing
selection issues. The packages map stays empty and redistribution flags
stay false. Supply private effective flags, selected record digests, all
input and response owners, linked archive members and verified installed
owners separately. Check contact details, optional components, source and
relinking obligations before any publication decision.
