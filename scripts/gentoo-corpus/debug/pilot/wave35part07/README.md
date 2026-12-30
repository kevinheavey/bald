# Wave 35 part 07 private notice evidence

Use Python 3.11+ with PyArrow and, for `--fetch`, curl. Run from the checkout
root in trusted private scratch outside Git. The cache contains original
sources. Every output directory must be new.

~~~sh
set -eu
umask 077
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave35part07
work=$(mktemp -d)
python3 -B "$p/extract.py" --fetch "$work/cache" "$work/review"
python3 -B "$p/extract.py" "$work/cache" "$work/offline"
diff -qr "$work/review" "$work/offline"
python3 -B "$p/test_wave35part07.py" "$work/cache" -v
~~~

Omitting `--fetch` disables downloads. The first command fills both the
[sources.py cache](../../sources.md) and `CACHE/<public revision>/<part>`.
A cache miss offline or a mismatch in either mode fails the extraction.
The three synthetic tests can also run without a cache argument.

## Pins and checks

* [kheavey/gentoo-linker-corpus-sources](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394)
  at `d816a027f196fc4fa25e17e3fa50815deac0e394` has SHA256SUMS digest
  `4a59b7efeca172f5aa8ed7882ae812cd8c213084ab82fc4decba748fa8b1e7f3`.
  `sources.Release` verifies both Parquet indexes, tree files, distfiles
  and Gentoo texts. Every indexed configuration must reference the exact
  ebuild and archive set. Compare each literal LICENSE with `targets.json`
  and every source row. Check size, BLAKE2B and SHA512 in the package
  Manifest for EBUILD, DIST and MISC metadata.xml. These packages have no
  AUX files. Read the EAPI 8 inherit lines statically, including the
  `meson` and `python-utils-r1` conditional branches. Account for 12
  distinct eclasses. No shell evaluation, builds or unpacking to disk.
* [kheavey/gentoo-linker-corpus](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01)
  at `74401795299e7be1654b8dd0f72a8b41ab0f639e`, part
  `gentoo-debug/recovery-20261230/w001/part-01`, has SHA256SUMS digest
  `a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd`.
  Its targets are fetchlog and genromfs. Verify all six overlapping texts
  (BSD, GPL-2, GPL-3, ISC, LGPL-2.1 and LGPL-3) byte for byte against
  Gentoo. The other nine texts come from the source release.

## Reading the evidence

`members.json` is keyed by CPV. It records the pins, all configurations,
the literal license, Gentoo `tree` hashes and `build_excerpts`. Each
`archives` entry gives a pinned URL, size, digest, archive root, regular
`members`, `excerpts`, review queues and resolved Qt resource paths.
Gentoo Ice has a top-level README beside its skin directory. Reject
non-regular files other than directories, duplicate names and unsafe paths.

Each `members_sha256` in `targets.json` hashes the bytes of Python
`json.dumps(mapping, sort_keys=True).encode()` for the map of root-relative
names to lowercase SHA-256 digests of complete original files. Use the
same calculation for `excerpts_sha256` with the map from member name to
range to digest. Preserve bytes, encoding and line endings. A `ranges` key
is `all` or space-separated inclusive one-based line ranges. Its value
lists member names separated by spaces. Explicit selections replace the
automatic choice of the first marked comment starting within 15 lines
for `.c .h .cc .hh .cpp .h.in .inc .mm`.

| CPV | Configs | Files | Selected files | Excerpts | Unselected code | No terms marker | No credit marker |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| app-text/lcdf-typetools-2.110 | 1 | 202 | 122 | 173 | 63 | 4 | 4 |
| dev-vcs/qgit-2.13 | 2 | 180 | 60 | 65 | 2 | 55 | 2 |
| media-plugins/audacious-plugins-4.6.2 including Ice | 2 | 969 | 601 | 682 | 89 | 22 | 6 |
| media-sound/yarock-1.5.1-r1 | 2 | 420 | 302 | 343 | 17 | 4 | 4 |
| Total | 7 | 1,771 | 1,085 | 1,263 | 171 | 85 | 16 |

`unselected` lists code without a selection. `no_terms` and `no_credit`
flag selected code whose excerpts lack the respective markers in
`extract.py`. These queues overlap. A marker may be just a reference.
Review other assets by comparing `members` with `excerpts` and
`qt_resources`. Join every range digest, including the 29 Gentoo header
selections, to `owners[cpv].upstream` in `owners.json`. Identical passages
share the first path per owner, leaving 727 distinct owner excerpts.
Directory separators become `__` in the reviewer's basenames.

### Implementation files without a selection

The 171 unselected files include 148 headers and 23 implementation files.
Start with the following 15 named in build lists under the indexed settings.
Archive extraction cannot establish which objects reached a particular link.

* LCDF's `liblcdf/Makefile.am` line 18 includes `strtonum.c` in
  `liblcdf.a`. Check which objects the linker extracted from this library.
* QGit's `CMakeLists.txt` line 84 names `src/inputdialog.cpp`. Review
  `inputdialog.h` too.
* Audacious enables `filewriter` and `vtx` by default. Their meson.build
  files name `convert.cc`, `info.cc` and `vtxfile.cc`. The other seven
  belong to modules disabled by the indexed flags (console, GTK, Qt and
  skins).
* Yarock's `src/CMakeLists.txt` lines 56, 58, 81–82, 125, 144, 148, 159,
  191 and 223 name ten units, including `starter.cpp`, `engine.cpp` and
  `service_lyrics.cpp`. The remaining unit is in the disabled mpv plugin.

## Review before any distribution

All configurations are amd64. QGit, Audacious and Yarock each have
variants with and without `test`. Follow every `exceptions` entry in
`targets.json` and compare with the actual prepared sources and captures.

* **LCDF** uses `kpathsea`. Resolve `GPL-2+` against README.md lines 99–118
  (only v2), the file banners and the individual program credits. Recover
  the binding Click license for the six implementations and templates.
  CLP has an explicit alternative. Check advertising restrictions, the
  modified md5 code and both private static libraries. `configure.ac`
  lines 27–32 enable Adobe code by default. Resolve Apache 2.0 OtherSubrs
  and glyph data compatibility, embedded notices, modification notices
  and the missing `make-glyphtounicode.pl`. Verify the conditional Autoconf
  exceptions in ar-lib, compile, depcomp and missing individually.
* **QGit** declares `GPL-2`. Retain COPYING.rtf, the About credits and
  the separate CC0 metadata. Check inputdialog, generated help, Qt 6
  Core5Compat and Widgets, the ten forms and all 79 SVG references.
  COPYING-ICONS introduces GPLv3 but reproduces the Breeze LGPL v3+
  grant. The GUI clarification cites section 5 (Combined Libraries).
  Section 4 addresses Combined Works. Verify both against the actual use,
  retain prominent notices and obtain preferred artwork sources.
* **Audacious** indexes `alsa mp3` without X or a GUI. Check the nine
  LICENSE tokens per module. The ebuild's BSD-2 grouping for glspectrum
  conflicts with its GPL v2+ banner. Both psf and xsf default on. Inspect
  PeOPS, PeOPS2, MAME, DeSmuME, SPU, the BIOS-copy comment at
  `src/xsf/desmume/NDSSystem.cc` line 952 and the XSFFile.cc reference.
  Review GME variants, missing Vorbis LGPL texts, Apple sample terms,
  public-domain claims and 49 translation headers. The no-X ebuild edit
  targets meson.build line 64, outside the line 11 copyright. Winamp2.9
  removal and Gentoo Ice installation are conditional. Review all skins,
  including Glare attribution and share-alike and Ice's own Artistic
  license, which differs from Gentoo's comparison text.
* **Yarock** indexes `qtmedia`. Compare `GPL-3` with the original Qt4/Qt5
  README grant and v2+ file banners. Trace Qt, Amarok and Clementine
  material and the shared Multimedia engine with no grant in its
  source file. The ebuild removes six files under `src/shortcuts`, leaving
  `shortcuts_manager.*`. Check the missing COPYING-CMAKE-SCRIPTS named by
  the BSD finders, 22 translation sources, D-Bus, 48 Qt resources including
  the font and lyrics XML, and installed icons. Preserve the non-UTF-8
  author line from `src/config.h.in`.

Use `--sources "$work/review/sources" --evidence "$work/review/owners.json"`
with [review_notices.py](../../review-notices.md) and matching private
recipe arrays. Omit `--public-part` because that option pins an older
pilot. The empty `packages` map selects no captures. The test uses
synthetic LICENSE rows and expects 20 draft files, no selected records
and unknown RESTRICT for each owner. All four remain unapproved.

Obtain effective flags and RESTRICT, map every input and response file,
and verify installed dependencies, generated files and any changes.
Provide the exact corresponding source, preferred modification inputs,
build and installation scripts, notices and any required relinking or
installation materials. Review contacts and additional terms privately.
The publication planner limits standalone generic notice filenames to
license tokens in the shard. Keep applicable additional terms with
attribution if needed. Keep caches, evidence and draft files outside Git.
