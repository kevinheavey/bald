# Wave 33 part 03 private target notices

Run from the checkout root with Python 3.11+ and curl. Keep the cache, drafts
and all extracted bytes outside Git. Output directories must be new.

```sh
umask 077
p=scripts/gentoo-corpus/debug/pilot/wave33part03
work=$(mktemp -d)
cache="$work/cache/d816a027f196fc4fa25e17e3fa50815deac0e394"
python3 -B "$p/extract_wave33part03.py" --fetch "$cache" "$work/review"
python3 -B "$p/extract_wave33part03.py" "$cache" "$work/repeat"
diff -qr "$work/review" "$work/repeat"
```

For all seven tests, also stage the exact CPVs with the source helper.
This adds both Parquet indexes to the same cache. The tests run offline.
With only `WAVE33PART03_CACHE` set, standard Python runs all except the
independent index check.

```sh
uv run --script "$p/../../sources.py" --cache "$work/cache" --out "$work/stage" \
  $(python3 -c 'import json,sys; print(*json.load(open(sys.argv[1])))' "$p/targets.json")
WAVE33PART03_CACHE="$cache" WAVE33PART03_RELEASE="$work/cache" \
  uv run --no-project --with pyarrow==27.0.0 python -B "$p/test_wave33part03.py" -v
```

## Evidence and scope

The cache directory name pins `kheavey/gentoo-linker-corpus-sources`.
The ten file tuples in `targets.json` match `sources.parquet` and all 11
target configurations. Pilot 2 checks the pinned SHA256SUMS, every fetched
or cached file and Gentoo Manifest size, BLAKE2B and SHA512 for DIST,
EBUILD, AUX and metadata.xml. Check the literal ebuild LICENSE against
the private effective value before combining evidence.

The public pin is `kheavey/gentoo-linker-corpus` at
`74401795299e7be1654b8dd0f72a8b41ab0f639e`,
`gentoo-debug/recovery-20261230/w001/part-01`. GPL-2, GPL-3 and LGPL-2.1
match both its pinned notices and the source release's Gentoo texts.
IJG and LGPL-2 come from the latter. A separate `publication_plan.check_indexes`
pass found none of these CPVs in the 399 public debug invocation indexes
at this revision.

Each `members_sha256` pins the UTF-8 list of regular member hashes in
SHA256SUMS format, sorted by full member name, with LF endings. Include
the three standalone supplements under their decompressed basenames.
Check both hddtemp symlinks separately. No archive is extracted to disk.
Selectors use root-relative fnmatch patterns (wildcards span slashes),
supplement basenames or full Gentoo AUX paths. First match wins. A colon
specifies space-separated, inclusive one-based ranges. Otherwise take all
bytes. Identical passages share their first path per owner. Directory
separators become `__` so versions remain visible in the reviewer's basenames.

In private `review/evidence.json`, follow `archives[cpv].excerpts` to
`members` or Gentoo `tree` hashes and to `owners[cpv].upstream` under
`review/sources`. The tests re-read 1,206 regular files, reconstruct all
640 selections and compare 321 distinct owner excerpts and five generic
texts through the reviewer. The 562 `gaps` entries include unselected
code, helpers, resources and explicit per-file questions even where a
passage exists. Space-separated gap patterns expand independently.
Membership in any of these sets says nothing about inclusion in a link.

## Decisions for private review

All source configurations here are amd64. The following flags and build
rules guide comparison with actual captures.

* **hddtemp** uses nls. AUTHORS is empty. The program and Debian
  copyright say GPL v2 or later. Check system gettext versus bundled
  Library v2+ code, Bison 1.35's output exception, regenerated helpers,
  translations and the merged drive database. Keep services and cron
  separate. The Debian diff applied in scratch. The NLS patch needed fuzz
  2 and the iconv patch applied cleanly. Debian already adds the SATA
  switch, so GNU patch skipped dontwake with `--forward` and duplicated
  it with `--force`. Verify the prepared tree. The README contact moved
  up three lines, the manual credit spelling changed and the POT credits
  became placeholders. Both changed passages have raw diff evidence.
  The French catalog credit omits the non-UTF-8 description.
* **fbida** has gif, png, tiff and webp, with and without test. All five
  patches applied in order with zero fuzz and preserved the selected
  passages. Identify the active JPEG version and obtain its full IJG
  README. The bundled note lacks the conditions and version 90 headers
  extend past the Gentoo text's 2012 date. Check documentation credit,
  changes, the 78 unselected C/header files and image origins. Without X,
  Motif/ida is disabled, but the ebuild installs the separate icon.
  Check RegEdit's Lesser v2 wording and X Consortium terms if applicable.
* **libcanberra** has configurations with and without pulseaudio.
  GTK is disabled. Match drivers, generated headers and relinking
  requirements by ABI. Check helper replacements after elibtoolize.
  The attributes.m4 output exception is explicit. ACX_PTHREAD only
  names GPLWithACException.
* **qmmp-plugin-pack** has libsamplerate with and without test. The ebuild
  requests FFAP, gated on TagLib. Goom and YTB default on. Check Goom's
  license change against both LGPL comments and Jeko's visible-credit
  request. Resolve the mmx.h grant on x86_64, ifs.c supporting documentation,
  Bison 1.875 and Flex inputs (grammar and lexer sources absent), embedded
  font, Qt generators and 300 translation files. Check plugin ancestry.
* **xwax** needs reconciliation before use. The ebuild says GPL-2 while
  COPYING matches GPL-3, consistent with the v1.8 change and all 69 C/header
  notices. Preserve the timecode warning. The Makefile notice survived
  the ebuild edits. Check the alsa/fallback xwax target separately from
  tests, utilities and installed scripts.
* **untrunc** defaults to shared FFmpeg and Makefile globs excluding the
  GUI. Eight of 44 C++ and header files have banners, including the
  AtomicParsley header. Check “version 2 or its successor”, the 36 other
  files, FFmpeg internals, linked configuration and snippet references.
* **adwaita-qt** selects Qt 6 with and without test. Check GPL-2 LGPL-2
  against LICENSE.LGPL2 (v2.1), 11 MIT-style source notices including
  three with GPL banners, and copied code. Check adwaitaqt_export.h,
  public/private libraries, plugin and embedded CSS from sassc or processed
  files. The example defaults off. The Qt 5 XCB finder refers to a missing
  COPYING-CMAKE-SCRIPTS.

For [notice review](../../review-notices.md), use the local texts and omit
`--public-part` because the reviewer pins an older part. Merge only matching
owners and the namespaced sources with independently checked base evidence.
The synthetic review leaves seven missing selections and seven unknown
RESTRICT issues. Supply actual restrictions, capture digests and input and
response-file owners separately. Check supplemental texts against the final
shard's license tokens, contacts, patch terms, corresponding source and
installation duties. No approval or redistribution decision is supplied.
