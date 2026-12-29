# Wave 33 part 02 target notices

Keep the cache, extracted bytes and review output private and outside Git.
From the repository root, use Python 3.11+ and curl. The pinned integration
tests also need PyArrow (tested with 27.0.0). The extractor uses the standard
library and the existing pilot helpers. Only `--fetch` permits downloads.

```sh
umask 077
p=scripts/gentoo-corpus/debug/pilot/wave33part02
work=$(mktemp -d)
python3 -B "$p/extract_wave33part02.py" --fetch "$work/cache" "$work/draft"
python3 -B "$p/extract_wave33part02.py" "$work/cache" "$work/replay"
diff -qr "$work/draft" "$work/replay"
WAVE33PART02_CACHE="$work/cache" python3 -B "$p/test_wave33part02.py" -v
```

## Evidence chain

* The [source release](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394)
  supplies nine distfiles for seven CPVs and ten configuration rows.
  The extractor verifies the pinned checksum list, both Parquet files, literal
  ebuild LICENSE and Gentoo Manifest sizes, BLAKE2B and SHA512 for EBUILD,
  DIST and all 18 indexed AUX files. The test compares every matching source
  row and checks the ebuild and distfile identities in each configuration.
* The [public pilot](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01)
  supplies BSD, GPL-2, GPL-3, ISC, LGPL-2.1 and LGPL-3. The other nine
  texts come from `gentoo/licenses` at the source pin. Templates and
  alternatives need checking against the actual grants. The reviewer's
  `--public-part` pins an earlier pilot. Omit it and use the explicit texts.
* `members_sha256` pins the entire sorted map from original member name to
  lowercase SHA-256, encoded by Python JSON with ASCII escaping and no spaces.
  The raw bzip2 patch contributes one decompressed member. No paths are unpacked.
  Each `members` or `aux` key selects `all` bytes or space-separated one-based
  inclusive line ranges. Line endings, BOMs and non-UTF-8 credits survive.
* In `provenance.json`, follow each archive's `members` and `excerpts`, or
  the Gentoo `tree` and `aux`, to the matching SHA-256 in `owners.json`.
  Identical bytes share a file within a CPV. Basenames retain the first
  original path with `__` separators. All origins remain in provenance.

| Target | Members checked | Members selected | AUX selected | Excerpts | Distinct | Code without excerpts |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| gam-server | 354 | 56 | 5 | 64 | 48 | 46 |
| julius | 884 | 39 | 1 | 45 | 45 | 722 |
| ttfautohint | 333 | 200 | 0 | 216 | 207 | 2 |
| calf | 944 | 141 | 0 | 243 | 184 | 11 |
| sox | 634 | 299 | 0 | 335 | 245 | 20 |
| noad | 67 | 33 | 2 | 42 | 41 | 10 |
| fityk | 420 | 182 | 0 | 206 | 88 | 89 |
| Total | 3,636 | 950 | 8 | 1,151 | 858 | 900 |

`unselected_code` lists C/C++ sources, headers, templates, parser inputs,
SWIG interfaces and XPMs matching `CODE` without a selected excerpt. This
includes tests and unused platforms. A selection can be only a credit,
generator stamp or reference. Check other scripts, data and generated files
against the complete member map and the actual build.

## Follow-up by target

* **gam-server** uses Gamin plus the FreeBSD patch and only `pkg.m4` from
  pkg-config for eautoreconf. The latter's exception concerns Autoconf
  distributions. Check the Linux inotify GPL v2 files, SGI patent limits,
  D-Bus borrowing in `gam_channel.c` and `gam_api.c`, and the patched
  `libgamin_shared.la` link even with `--disable-libgamin`.
* **julius** relies on project metadata and AGPL terms for the largely
  unmarked source tree. Recheck section 13, asset exclusion and credits for
  translations, encodings and codecs. CMake lists tinyfiledialogs and falls
  back to the modified zlib and libpng only if PNG is unavailable. Check
  alteration marking, dirent and the CMake modules' missing Copyright.txt.
* **ttfautohint** leaves both alternatives open. Compare the 2006 upstream
  FTL with Gentoo's 1996–99 text and check documentation credits. COPYING's
  exception covers processed font bytecode and has a modified-version caveat.
  Check SDS's third clause, the llrb edit, FreeType-derived files and gnulib
  Lesser v2, 2.1 and 3 wording. Compare shipped Bison 3.0.4 GLR and Flex 2.6.4
  outputs with regeneration under `lib/local.mk`. Qt and docs are disabled.
* **calf** has 12 GPL v2+ headers across host and GUI files alongside
  Lesser v2+ banners and an LGPL-2.1 ebuild. Compare `src/CMakeLists.txt`
  with the actual core, makerdf, JACK, GUI and LV2 inputs. Check PFFFT's
  FFTPACK terms, module credits, Orfanidis, LV2 variants, Windows getopt
  advertising, unmarked `lv2wrap.cpp` and soundfont provenance.
* **sox** ships GPL v2 COPYING and `opus.c` alongside different library
  summaries. Trace `synth.c`, `band.h`, Apple AIFF, Sun, WOL and ZPL terms.
  Check `configure.ac` system versus bundled choices, FFmpeg execution and
  optional PNG. Recover libgsm COPYRIGHT and mingw-w64 AUTHORS. Check LPC10,
  f2c, copied fragments and the Dolby B README's public domain assumption.
* **noad** links tools, VDR classes and SVDRP through `libnoad.a`. Verify
  FFmpeg 4 versus libmpeg2, unmarked decoders, checkMarks and showindex.
  Trace references to missing `vdr.c`, stacktrace.h and borrowed definitions.
  The mpeg2dec credits in `mpeg2wrap.cpp` need comparison with the separate
  decoder in `Makefile.am`.
* **fityk** lists MPFIT, ROOT background, Voigt and generated Lua bindings
  in `fityk/Makefile.am`. Obtain MPFIT DISCLAIMER and ROOT LICENSE and
  CREDITS. Resolve GPL-2 versus v2+ and the SWIG interface's v2 wording.
  Check Lua 5.1, Numerical Recipes, Bob Wells and SWIG runtime provenance.
  The wxWindows 3.1 exception is a candidate for unversioned wxWidgets
  references. Verify GUI use, modifications, excluded tabular data and icons.

## Private handoff

In scratch, 11 patches applied in ebuild order with `patch -p1 --fuzz=0`.
After those patches and the Gamin and ttfautohint sed edits, 761 excerpts
in the five prepared trees matched in place. Both D-Bus comments moved down
one line. Gamin's kqueue credit changed. Compare the original lines 33–49
with patch lines 441–444 for Lefort and Dupre. The two older SoX AUX patches
were verified only. Extraction always reads original inputs.

Use the draft's `sources/wave33part02` under the shared sources root.
Merge only matching owners after checking the effective LICENSE and actual
archives. Follow [draft notice review](../../review-notices.md) for installed
owners, RESTRICT, selected records and input owners. Synthetic target-only
review leaves seven unknown restrictions and seven missing selections.
The empty packages map approves nothing. Review contact details, exception
eligibility, regenerated files, corresponding source and relinking duties
before any publication decision. No builds, capture assignments, signature
checks or redistribution decisions are supplied here.
