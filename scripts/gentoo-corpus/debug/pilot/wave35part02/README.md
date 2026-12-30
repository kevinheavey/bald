# Wave 35 part 02 private target notices

Run from the repository root with Python 3.11+, PyArrow and curl for fetching.
Use a trusted private directory outside Git. Keep the cache, extracted bytes,
audit, owner fragment and reviewer drafts there. Each output directory must
be new. The first command populates both revision directories in the cache.

```sh
umask 077
p=scripts/gentoo-corpus/debug/pilot/wave35part02
work=$(mktemp -d)
python3 -B "$p/extract.py" --fetch "$work/cache" "$work/review"
python3 -B "$p/extract.py" "$work/cache" "$work/replay"
diff -qr "$work/review" "$work/replay"
python3 -B "$p/test_wave35part02.py" "$work/cache" -v
```

Without `--fetch` a cache miss fails offline. A hash mismatch fails in either
mode. The extractor reads tar members in memory and never runs shell recipes,
generators or package code. The tests reopen every member and reconstruct
the reviewer's source bytes, including original encodings and line endings.

## What is pinned

The [public pilot](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01)
has SHA256SUMS digest
`a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd`.
Its provenance binds the [source release](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394),
the release checksum list and both Parquet indexes. The extractor verifies
those bindings and matches FDL-1.3, GPL-2, GPL-3, LGPL-2.1 and LGPL-3 against
the pilot notice digests. All texts come from the pinned Gentoo licenses.
Additional texts are comparison material. File-specific grants still need review.

The eight configuration rows each resolve to one ebuild and one distfile.
GNOME Dictionary, pangomm and GogglesMM each have rows with and without
`test`. Keep both until the actual USE set is known. Each source tuple,
literal ebuild LICENSE and SHA-256 is checked. The Gentoo Manifests also
verify size, BLAKE2B and SHA512 for five DIST, five EBUILD, five metadata.xml
and six AUX files. The eclass lists trace literal inheritance through the
pinned EAPI branches, including `eapi8-dosym` for GNOME's EAPI 7 and
`rust-toolchain` for pangomm's EAPI 8. Compare the 27 distinct candidates
against actual inherited files and the build profile.

| Exact CPV | LICENSE | Members | Selected | Code without excerpts | Eclasses | Excerpts |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| app-dicts/gnome-dictionary-40.0-r1 | GPL-2+ LGPL-2.1+ FDL-1.1+ | 234 | 197 | 9 | 13 | 385 |
| dev-cpp/pangomm-2.56.2 | LGPL-2.1+ | 530 | 156 | 6 | 17 | 240 |
| games-util/dfarc-3.14-r2 | GPL-3 BZIP2 | 128 | 93 | 3 | 5 | 152 |
| media-sound/gogglesmm-1.2.5-r1 | GPL-3 | 1,221 | 942 | 100 | 7 | 1,050 |
| sci-electronics/xoscope-2.3 | GPL-2 | 62 | 35 | 7 | 6 | 73 |
| **Total** | | **2,175** | **1,423** | **125** | **48 uses** | **1,900** |

In [targets.json](targets.json) select `all` or one-based inclusive line
intervals separated by spaces. A range such as `B162-178.Author` selects
one-based inclusive **bytes** for a named text field in a PNG, GIF or MO.
Only the field value is included, with its label in the filename. The full
binary member remains pinned. Names are root-relative.
Explicit passages take precedence over the two fixed GogglesMM comment
layouts. For each CPV the three SHA-256 pins hash Python
`json.dumps(mapping, sort_keys=True).encode()` with default separators.

* `inventory_sha256` covers every regular archive member, mapping names
  to lowercase full-file SHA-256. In `members.json`, combine `members`
  and `other_members` to recover this map.
* `members_sha256` covers the selected subset before slicing. `unselected`
  lists files matching the code, template and resource suffixes in `CODE`
  without passages. A selection can be just a generator stamp or a credit.
  Review the complete inventory for other scripts, data and assets.
* `excerpts_sha256` covers `excerpts`, mapping each full archive or Gentoo
  path to ranges and exact byte digests. `tree` also includes full hashes for
  the package files and eclasses. The reviewer prints basenames, so each
  upstream filename preserves its origin with `__` separators and a `.L`
  suffix for lines or a `.B` suffix for bytes. Repeated headers stay
  associated with each file.

A separate scratch check applied all six Gentoo patches in ebuild order
with GNU patch `-p1 --fuzz=0`. Two DFArc nowindres hunks had offsets of
9 and 11 lines. All 1,814 archive passages still matched. The other 86
passages cover Gentoo headers and named authors, including the Meson and
GogglesMM patch credits. Both DFArc patches and the xoscope patch lack
their own notice. Check the OpenSuSE origin of the wxString edit. Recheck
any regenerated or further modified files after preparation.

## Checks against an actual capture

* **GNOME Dictionary** builds one executable. Compare the 15 GPL v2+ files,
  26 GNU **Library** v2+ files and two Lesser v2.1+ sidebar files against
  `COPYING.libs` (2.1). Check the Evince and Red Hat credit, the GtkSourceView
  copy in `gdict-defbox.c`, generated enums and marshallers and embedded UI.
  AppData declares CC0 metadata and a project expression with LGPL-2.0+ and
  GFDL-1.3. `COPYING.docs` is 1.1. Mallard has CC BY-SA 3.0 with page credits.
  Six older help catalogs (da, en_GB, eu, it, oc, sl) retain GFDL 1.1+ grants,
  collection conditions and disclaimers. Five other catalogs retain obsolete
  `#~` versions. Keep translator and fuzzy markers in context. Check the
  manual and screenshots separately. Two SVGs and two PNGs credit the GNOME
  Design Team under BY-SA 4.0. Preserve the Internet Society notice and
  copying and modification limits in RFC 2229.
* **pangomm** sets `maintainer-mode=false`. Trace 25 pairs of `.hg` and
  `.ccg` templates, the definitions and mm-common scripts to the 75 gmmproc
  2.86.0 files (including private headers) and `wrap_init.cc`. Check headers
  and relinking for each ABI with glibmm, cairomm, libsigc++ and Pango.
  Separate GPL v2+ `generate_defs_pango.cc`, `tagfile-to-devhelp2.xsl` and
  `COPYING.tools` from the LGPL library. Neither row enables gtk-doc or dot.
  Check Doxygen and jQuery MIT terms and Touch Punch's MIT or GPL v2 choice
  for the shipped reference tree. Some license lines also contain minified JS.
  The logo GIF names a source PNG absent from this archive.
* **DFArc** has v3+ source headers. Preserve both `COPYING.DFArc*` histories.
  Check Andrew Reading's binary reproduction clause, DB and accompanying
  software source-access terms, produced-file carve-out and Sleepycat
  disclaimer. Check Seth A. Robinson's credit, reserved media rights and
  Microsoft exclusions. The windres patch leaves the converted Dink icon
  in `icon_xpm.cpp`. Its XPM, `src/dink.ico` and `share/pixmaps/dfarc.png`
  have identical 32×32 pixel signatures (ImageMagick `identify -format '%#'`).
  `DFArcFrame.cpp` calls `SetIcon` with this data. Verify the linked
  clarification before relying on it.
  The altered bzip2 code in `BZip.cpp` identifies 1.0.6 while AUTHORS and
  Debian say 1.0.4. Retain the actual Seward and Beucler terms, marking and
  non-endorsement conditions. Recover the cited bzip2 README and verify
  external libbz2. `Options.cpp` adapts wxWidgets 2.8.8 code. Establish the
  original grant and any applicable object-code exception independently
  of wxGTK 3.2. Check wxGlade inputs, NLS credits, the X Consortium
  publicity clause and the file-specific Autoconf and dh-make permissions.
* **GogglesMM** has v3+ application notices. Gentoo sets `WITH_CFOX=OFF`
  and requires external FOX 1.7.80 or later. Inspect the LGPL3 widget and
  GPL changes in `GMTrackList.*`, Lesser v3+ `GMAlbumList.h`, Lesser v2.1+
  `GMDBus.h`, unmarked player files and the pre-1.7.55 guard in `GMLyrics.cpp`.
  `cfox/LICENSE_ADDENDUM` requires visible identification for its static
  relinking exemption. It covers unmodified FOX only and excludes derivatives
  and other libraries. Compare its exact wording with `README.FOX`, the
  About box and the external version. Retain the bundled credits, including
  `fx.h` (2.1+), FXRex conditions, FXhalf and X11 adaptations.
  Gentoo selects static GAP. Trace ALAC/MP4, the Hammerton MIT code, the
  Aladdin/Deutsch MD5 fallback with stream off and the GPL v2+ FLAC fragment
  in `ap_aiff.cpp`. Check actual plugins, the OpenSSL guard, CMake Debug test
  condition, Tango and GNOME icons and Gyurka Jansen's logo. Five reswrap PNGs
  contain attribution or terms. In particular, the GNOME-Colors RSS icon
  links GPL 2.0 and `GMIconTheme.cpp` loads it for podcasts. Resolve its
  version, modifiable source and compatibility with the application before
  use. Keep the separate Steiner and Calamandrei credits. The seven shipped
  MO headers match the PO fields apart from the omitted POT creation date.
  Check installed languages against LINGUAS. Of the 100 files without code
  excerpts, 49 are XBM resources and 40 are codec headers.
* **xoscope** refers to README and COPYING. Compare GPL-2 with the spec and
  AppData. Keep the Witham and Schiller credits and check Tranter's original
  scope and VanBaren's historical realfft.c credit against today's FFTW code.
  The two Baccala public domain declarations cover the optional COMEDI
  sources. Check ALSA, GTKDatabox and `fft.h`. Reconstruct `builtins.h` from
  the m4 CSS inputs, Glade, `operl.in` and `operl.help`. PNG conversion is
  commented out and the image is installed separately. Keep the hardware
  disclaimer. Recheck helper replacements after `eautoreconf`, MIT's supporting
  documentation and publicity terms, public domain `mkinstalldirs` and the
  Autoconf exceptions. In `ltmain.sh` the Libtool conditions accompany GPL v2+
  and v3+ sections. The v3+ option parser lacks the corresponding exception.

## Handoff

Use `review/owners.json` as the evidence fragment and `review/sources` as
the source root for [review_notices.py](../../review-notices.md). Omit
`--public-part` because the reviewer pins a different pilot. No target
appeared in this pilot's recipes or in a separate `publication_plan.check_indexes`
check of all 399 public debug invocation indexes at the requested revision.
The source configurations and ordinary package index cannot establish the
effective debug settings.

The integration test supplies LICENSE-only recipe stubs and an empty base.
The reviewer CLI exits 1 with exactly two issues per CPV, no selected records
and unknown RESTRICT. The owner fragment has an empty `packages` map.
There are no approvals. Inspect all warnings and contact details privately.

Before distribution, verify real capture and installed flags, input and
response-file owners, selected archive members, generated code, assets,
toolchain and runtime exceptions. For every covered copyleft input supply
the exact archives, preferred modifiable sources, changes and dates, ebuild
directory, eclasses, scripts, build settings and reproduction instructions.
Check combined-work terms, relinking materials and installation information
where applicable. Keep source access with the distribution. An upstream
mirror or this notice fragment alone cannot establish compliance.
