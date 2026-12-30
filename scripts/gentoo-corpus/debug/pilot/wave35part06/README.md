# Wave 35 part 06 private target notices

Run from the Bald root with Python 3.11+, PyArrow, curl for the initial
fetch and GNU patch for the tests. Use trusted private scratch outside Git.
Each extraction needs a new output directory. The first command that runs
the extractor fetches missing public files without credentials. The second
uses only that cache. Both verify every input they read.

```sh
set -eu
umask 077
p=scripts/gentoo-corpus/debug/pilot/wave35part06
work=$(mktemp -d)
python3 -B "$p/extract.py" --fetch "$work/cache" "$work/review"
python3 -B "$p/extract.py" "$work/cache" "$work/repeat"
diff -qr "$work/review" "$work/repeat"
python3 -B "$p/test_wave35part06.py" "$work/cache" -v
```

Keep the cache, excerpts, JSON and review drafts private. They contain
original text, names and contact details. Discard partial output after an
I/O failure. The extractor never evaluates recipes or runs upstream code.

## Pins and checks

* [Source release](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394)
  uses revision `d816a027f196fc4fa25e17e3fa50815deac0e394` and SHA256SUMS digest
  `4a59b7efeca172f5aa8ed7882ae812cd8c213084ab82fc4decba748fa8b1e7f3`.
  [Release](../../sources.py) verifies both Parquet indexes and the files
  under `CACHE/<source revision>/`. The four indexed distfiles agree with
  all five configuration rows. [targets.json](targets.json) fixes their
  paths, sizes, hashes, ebuild hashes, literal LICENSE and exact USE strings.
  Gentoo Manifest checks cover size, BLAKE2B and SHA512 for DIST, EBUILD,
  MISC and AUX. The package trees include three patches and two M4 files.
* [Public pilot](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01)
  uses revision `74401795299e7be1654b8dd0f72a8b41ab0f639e`, part
  `gentoo-debug/recovery-20261230/w001/part-01` and SHA256SUMS digest
  `a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd`.
  Keep `CACHE/<public revision>/<part>/` for offline verification too.
  The two target recipes (fetchlog and genromfs) and four installed recipes
  contain none of these CPVs. BSD, GPL-2, GPL-3, HPND, ISC and LGPL-2.1
  match the Gentoo texts byte for byte. LGPL-2, MIT, Apache-2.0 and
  Apache-2.0-with-LLVM-exceptions come from the source release alone.

| CPV | Ebuild LICENSE | Regular files | Selected files | Upstream entries | Unselected code |
| --- | --- | ---: | ---: | ---: | ---: |
| app-text/crwx-ng-0.3.1-r3 | GPL-2+ | 109 | 40 | 64 | 4 |
| dev-util/geany-2.1 | GPL-2+ HPND LGPL-2+ LGPL-2.1+ | 1,755 | 761 | 945 | 73 |
| media-gfx/sane-frontends-1.0.14-r7 | GPL-2 | 67 | 46 | 89 | 7 |
| media-sound/volumeicon-0.5.1-r2 | GPL-3 | 68 | 27 | 67 | 1 |

`members.json` records every regular member by root-relative path. The
selected `members` and the union with `other_members` respectively reproduce
`members_sha256` and `inventory_sha256` by hashing Python
`json.dumps(hashes, sort_keys=True).encode()`, where each value is the
lowercase SHA-256 of the complete original bytes. The extractor rejects
unexpected paths, duplicates and links and reads tar members in memory.
`unselected` lists remaining code, headers, templates and XPMs matching
`CODE` in the extractor. Inspect the rest of `other_members` as well.
A selection may be just a credit, generator reference or unresolved claim.
Of the 85 unselected code paths, 62 are Geany tests. The other Geany
paths include config.h.in, both repoinfo files, both marshal files,
two filetype definitions, two templates and two documentation examples.

There are 1,125 archive excerpts from 874 files plus 40 Gentoo excerpts.
`ranges` uses inclusive one-based lines or `all`. Spaces separate ranges
and filenames in the selectors. The five `png_text` selections become
lists in the audit and retain just the original PNG tEXt values.
`tree` hashes 30 distinct recipe and build files, including 13 eclasses
reached through column-one `inherit` lines. Geany's conditional inherits
do not apply to 2.1. Confirm the actual build environment independently.
`gentoo_ranges` identifies ebuild, eclass, patch and macro credits.
The reviewer uses basenames, so attachment labels replace path separators
with `__` and add `.Lfirst-last` or `.tEXt-key` where applicable. The tests
compare every attachment with its source bytes, including CRLF.

Compare these hashes before reusing the private output.

| Output | SHA-256 |
| --- | --- |
| `owners.json` | `0a146861e4194b47361225ad5966ff72f353e0ac464ef1f497cb9aafb0e3c370` |
| `members.json` | `a56e27d5f069fb3645fb703c0166c1048813b5e26c4b4a9b449b21e6ea3edb76` |

## Matching to a build

**crwx-ng.** The `uses` list retains both configurations, which differ by
`test`. The wave 32 `use` field gives the row without `test` as a reference
only. Match the real flags before binding records. Check the 12 C++ sources
in `src/CMakeLists.txt`, headers and generated config.h. Preserve the fork
credits and reconstructed authorship caveat from ChangeLog. The test
compares every entry in the ZIP embedded by `src/resources/icons_res.h`
with all 48 corresponding PNGs. Keep makeres.sh and crrcconv.pl. Two
player_playlist author fields say Unknown. Resolve grants and editable
sources for those images, the other icons, included cr3.xpm, backgrounds
and textures. Check crengine-ng, wxGTK and optional components separately.
The LLVM exception is specific to the CI formatter helper.

**Geany.** The indexed row enables VTE with X and Wayland flags absent.
ChangeLog records a switch to collective notices and first publication
years. Consult version history for individual authorship.
The ebuild disables static installation and HTML/PDF builds. Trace
libgeany's Lexilla, Scintilla and tagmanager convenience libraries through
to libctags, included sources such as gb.c, and individual plugins.
Confirm the system probes before relying on the absence of bundled GNU
fnmatch (Library GPL v2+) or regex (Lesser GPL v2.1+). The latter includes
other C files. The referenced gnu_regex/README.txt is absent.

* Keep both Neil Hodgson License.txt files, the older manual notices and
  the lexer credits. Check the specific HPND supporting-documentation
  condition, the GPL versions in the ctags parsers, the modified Windows
  dirent import and the public domain claims. In ctags/dsl/es.c retain the
  MIT grant and the separate three-clause BSD terms at lines 870–903,
  including binary reproduction and non-endorsement.
* Recover the four optlib .ctags files and optlib2c, generator scripts
  including gencxxtypedumper.sh, enumstr.sh, update-python-identifiers.sh,
  GenerateCharacterCategory.py and GenerateCaseConvert.py, and the
  applicable Unicode notices. The tables cite Unicode 15.1.0 and copied
  9.0.0 PropList values. Confirm the actual data versions and rights
  before choosing a Gentoo Unicode variant. Check marshal generation and
  Scintilla interface sources too.
* Review the 45 color schemes, 47 PO files and compiled catalogs, icons,
  templates, docs and fixtures before redistributing the archive. The test
  matches 47 last-translator fields. Verify actual rights transfers beyond
  the expectations in po/Makevars. The Tango Save All PNGs and SVG
  claim public domain status. The other Save All SVG specifies LGPL-2.1.
  The build icon has an empty license URI. Resolve the NAG copyright in
  stdcall.f and the rights reserved by GNSS Sensor in vhdl-local.vhd
  and vhdl-process.vhd even if the samples never entered a link.
  Check the TeX tutorials and the Snort FAQ. Retain the separate Apache
  and BSD fixture terms. A license name in a template or code example
  does not establish distribution rights for the sample itself.

**sane-frontends.** With gtk and gimp absent, expect scanadf, liblib.a
and external sane-backends. Check actual member inclusion. The GUI link
rules also use libsanei.a. Eleven library and header passages give the
SANE linking exception. Check its limits, independent GPL grounds and
modification choices for each file. The frontend has its own GPL grant.
Check configuration guards, GNU getopt, Library GPL replacements and
the missing COPYING.LIB. When HAVE_SNPRINTF is absent, lib/snprintf.c
provides a fallback under Patrick Powell's seven-clause LPRng Artistic
text. Its wording differs from Gentoo's generic Artistic file.
Resolve modification, binary distribution, fee and endorsement
conditions. Check the unmarked replacements, GUI and font origins,
the MissingCapsFlag patch and both M4 grants.
Changelog traces getenv, isfdtype and vsyslog to sane-backends and
credits the Tristan Hill and Paul Walmsley scanadf patches.

**Volumeicon.** The expected backend is ALSA, with OSS and libnotify
disabled. Preserve the MIT bind.c and keybinder.h credits, the GDK
derivation and Clemens Ladisch's ISC notice in alsa_volume_mapping.c.
Check the unmarked header. Keep Jakub Steiner's GPL/2.0 appicon.svg
metadata with its notice, source and share-alike requirements. Resolve
its scope alongside the GPL-3 application, 32 theme PNGs, UI and translations.

## Private review and source obligations

The tests check hashes after Geany's filetype edit, both SANE patches
followed by the GTK and GIMP macro appends, and Volumeicon's libnotify
patch. All 14 excerpts from edited files survive these changes. GNU patch
uses `-p1 --fuzz=0` on temporary copies. No eautoreconf or build ran.
Compare generated files, patches and changes against the actual prepared
sources, especially after SANE and Volumeicon regeneration.
Keep the Autoconf, Automake and Libtool exceptions with their precise
files and conditions. Check Bootstrap's alternative licenses separately.

For [notice review](../../review-notices.md), pass `review/owners.json`
as `--evidence` and `review/sources` as `--sources`. Omit `--public-part`
because that option pins an older part. Merge only matching owner entries
and their `sources/wave35part06/` subdirectory. The empty `packages` map
selects no records. Synthetic LICENSE-only rows produce exactly four
missing selections and four unknown RESTRICT issues. Redistribution stays
false. Check all private exception notes and additional terms. Generic
templates cannot replace file-specific notices.

Obtain effective LICENSE, RESTRICT, USE and distfile selections, record
digests, input and response-file ownership, and verified installed recipes.
Check toolchain and library owners separately. Review contact details,
conditions, disclaimers, dates and modifications. Withhold unresolved
cases. For published copyleft objects the distributor needs to provide
exact corresponding sources, including preferred editable inputs,
interface definitions, ebuild trees, eclasses, patches and scripts for
building and installing. Keep them available with the objects as required
by GPL v2 section 3 or GPL v3 section 6, including applicable installation
information. A transient mirror link is insufficient. For LGPL components
check library source, reverse engineering for debugging modifications,
and the applicable relinking materials or shared-library replacement path.
These excerpts and hashes alone cannot fulfill those duties.
