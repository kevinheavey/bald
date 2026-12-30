# Wave 35 part 04 private target notices

Run from the checkout root with Python 3.11+, PyArrow 17+ and curl. The
pinned tests also use GNU patch. Keep the cache, outputs and drafts in
trusted private scratch outside Git. Give each run a new output directory.

```sh
umask 077
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave35part04
work=$(mktemp -d)
python3 -B "$p/extract.py" --fetch "$work/cache" "$work/review"
python3 -B "$p/extract.py" "$work/cache" "$work/repeat"
diff -qr "$work/review" "$work/repeat"
python3 -B "$p/test_wave35part04.py" "$work/cache" -v
```

Only `--fetch` permits anonymous downloads of missing files. Both modes
verify cached bytes and fail on mismatches. The cache mirrors the two
datasets under their revision IDs. Run the following optional check to
stage the five recipes and archives separately from the notice evidence.

```sh
python3 -B "$d/sources.py" --offline --cache "$work/cache" --out "$work/stage" \
  app-office/grisbi-3.90.1 dev-tex/catdvi-0.14-r2 media-gfx/sane-airscan-0.99.36 \
  media-sound/pnmixer-0.7.2-r3 x11-plugins/wmpasman-2.2
```

## Pins and coverage

The [source release](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394)
has SHA256SUMS digest
`4a59b7efeca172f5aa8ed7882ae812cd8c213084ab82fc4decba748fa8b1e7f3`.
The [public pilot](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01)
has SHA256SUMS digest
`a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd`.
Its provenance pins the source revision, checksum list and both source
indexes. Its targets are fetchlog and genromfs. The extractor checks the
Gentoo GPL-2 and GPL-3 texts against both manifests. LGPL-2, FDL-1.1 and
CC0-1.0 come from the source release. Additional texts aid comparison.

For these five CPVs the extractor checks all six indexed configurations,
the problems index, source rows, ebuild paths, hashes and literal LICENSE
assignments. It checks Gentoo Manifest size, BLAKE2B and SHA512 for five
DIST, five EBUILD, five MISC and ten AUX files. It records all ten patches
but follows only the eight named by these recipes. In `targets.json` a
null patch range means no selected patch attribution. The 13 distinct
eclasses follow literal `inherit` statements. Ebuilds and upstream code
never run during extraction.

| CPV | LICENSE | Regular files | Selected files | Archive passages | Gentoo passages | Unselected code |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| app-office/grisbi-3.90.1 | GPL-2+ | 1,101 | 254 | 274 | 10 | 192 |
| dev-tex/catdvi-0.14-r2 | GPL-2+ | 119 | 57 | 63 | 6 | 20 |
| media-gfx/sane-airscan-0.99.36 | GPL-2 | 73 | 54 | 54 | 3 | 0 |
| media-sound/pnmixer-0.7.2-r3 | GPL-3 | 89 | 49 | 69 | 12 | 1 |
| x11-plugins/wmpasman-2.2 | GPL-2 | 47 | 19 | 44 | 5 | 11 |
| Total | | 1,429 | 433 | 504 | 36 | 224 |

`members.json` records archive URLs, sizes, hashes, configurations, patch
order and Gentoo tree hashes. Its `use` field gives the first indexed USE
string in sorted order. Check `configurations` for both PNMixer variants.
For each archive, `members` maps selected root-relative names to whole-file
SHA-256 digests and `other_members` covers the remaining regular files.
`members_sha256` pins the selected map and `inventory_sha256` pins their
union, each hashed as Python `json.dumps(mapping, sort_keys=True).encode()`.
Grisbi's three symlinks are checked separately and never followed.

The `ranges` keys specify `all`, inclusive one-based line ranges, or
`png:Keyword` for the original value of a named PNG tEXt chunk. Spaces
separate selectors and filenames. Under `sources/wave35part04/`, `__`
preserves directory boundaries in reviewer basenames, `.Lfirst-last`
locates lines and `.tEXt.Keyword` identifies metadata. Original bytes
survive, including CatDVI's non-UTF-8 credits. The 540 passage references
share 527 files, plus five generic texts. The pinned tests reconstruct each
passage, check common notice markers in text files and exercise the reviewer.
`unselected` lists other files ending in `.c`, `.cc`, `.cpp`, `.h`, `.h.in`,
`.m`, `.xpm` or `.enc`. Review scripts, resources and unmarked code too.
A selection may be only a credit or a reference to another work.

## Matching to a build

A separate check verified the public release's licenses, packages,
invocations and objects Parquet hashes against pilot provenance. All five
LICENSE values and non-test USE sets agree at Gentoo tree
`57dec8dc002a965c647f8d7acd4ffb459e7a31fc`. The 14 compile links include
six shipped outputs, two build tools and six tests. These are comparison
data. A matching name alone cannot establish a debug link or ownership.

`test_release_inputs` compares selected C filenames against fingerprints
from that check. For CatDVI, PNMixer and WMPasMan take distinct input
object basenames with empty owner in the CPV's compile rows. Normalize
`wmpasman-NAME.o` and `NAME.c.o` to `NAME.o`. For Grisbi and AirScan take
`ar t` names from the corresponding release archives. The archive check
used only their stored ranges in the indexed packs and verified size and
SHA-256 after zstd decompression. Each fingerprint hashes sorted names with
one LF per name. Extraction and tests need no object downloads.

| Public input | Members | Uncompressed SHA-256 |
| --- | ---: | --- |
| libgrisbi.a | 183 | `b482d418e8bf19324dc41d614f5b40955207157d547c7486b7ed06fae7590f0d` |
| libairscan.a | 35 | `56d479bc20a2173aa0ba57ec60a13668d66b0be2da73c4265a06c45190ca05d0` |

GNU patch 2.8 applied the eight named patches in ebuild order with
`-p1 --batch --forward --fuzz=0` in scratch, changing 14 files. All 230
selected archive passages across those four CPVs survived byte for byte.
CatDVI's `kpathsea.c` lines 31–35 moved to 37–41. PNMixer's garbage-value
patch applied to `src/ui-tray-icon.c` with offsets of −20 and −28 lines.
Recheck local edits and files regenerated by Autotools, CMake and other
build steps against the actual prepared trees.

Read each `exceptions` entry in `targets.json` with the corresponding bytes.

* **Grisbi** enables `nls ssl`. Check the OpenSSL exception in README
  lines 110–118 against the executable, libcrypto and modifications.
  Keep the product acknowledgments. The release lists libcrypto from
  `dev-libs/openssl-3.5.9`. Grisbi's `libgrisbi.a` includes the GnuCash and
  OpenSSL objects. With `goffice` off, trace the Galeon-derived files
  and the GTK-derived `go-optionmenu` pair offering
  v2 or v3 only. Compare the Library GPL v2+ `gtk_combofix.h` with the
  GPL v2+ implementation. Trace copied libofx types even with `ofx` off.
  Check all 73 inputs to `grisbi_resources.c`, Steiner's PNG credits, other
  artwork, 19 translations, CC0 metadata and platform-specific files.
  The French manual cites GFDL 1.1+ in section 2.7. Locate its editable
  source and check transparent-copy requirements and the other manuals.
* **CatDVI** builds `catdvi` with a kpathsea patch and `eautoconf`.
  Verify the actual kpathsea version and the system, kpathsea or bundled
  GNU getopt path. The 21 distinct release objects include both generators
  and omit bundled getopt. The release lists the library input under
  `dev-libs/kpathsea-6.4.0_p20240311-r1`.
  Trace `adobe2h`, `pse2unic`, generated headers and
  all 18 encoding vectors. Recover the terms for Adobe Glyph List 1.2,
  DVIPSk sources and the dvips manual excerpt. Check AUTHORS for file
  assignments including `tfminfo.c`.
* **SANE AirScan** carries two v2-or-later notices with distinct
  executable linking exceptions in LICENSE and `sane_strstatus.c`.
  Check each library, modification and any independent GPL grounds.
  Keep both Joyent/Node permission notices and the BMP and TIFF credits.
  The release backend, discovery tool and five tests use `libairscan.a`,
  including `http_parser.o` and `sane_strstatus.o` in its inventory. The
  sixth test uses the shared backend. Check temporary objects, archive
  extraction, the version script and the separate fuzzer terms.
  The two older patches belong to 0.99.27.
* **PNMixer** lists `nls` with and without `test`. All 16 release object
  names match selected C files. Preserve Ladisch's
  permission at `src/alsa.c` lines 74–84 for the adapted alsa-utils code.
  Check OBMixer and other origins, all ten translations and GTK UI inputs.
  Two obsolete translation strings say GPL v3 or later. The C and header
  notices specify v3. Resolve rights to the modified Paul Davey Umicons
  Volume 2 artwork before distributing any icons or the whole archive.
* **WMPasMan** has six Brad Jorsch v2-or-later notices. Compare their dates
  with `debian/copyright`. Two of the seven release objects correspond to
  files without notices, `clipboard.c` and `popup_editpassword.c`.
  The release `libb0rken.a` digest matches the eight-byte header of an
  empty ar archive. Check the conditional
  `pipe2` replacement, `letters.xpm` included by `dock.c` and libsecret.
  Distinguish the GPL v3+ Autoconf macro's output exception from the
  distribution exceptions on other helpers. Check the X Consortium name
  restriction in `install-sh` and replacements made by `eautoreconf`.

## Private handoff

Use `--sources "$work/review/sources"` and `--evidence "$work/review/owners.json"`
with [review_notices.py](../../review-notices.md). Merge only matching owner
entries into a broader review and keep `wave35part04/` under the source root.
Omit `--public-part` because the reviewer pins an earlier pilot. The empty
`packages` map selects nothing. Synthetic LICENSE-only recipes give exactly
`no selected records` and `unknown RESTRICT` for each CPV. Every
`redistributable` flag stays false. No approvals are supplied.

Obtain the actual effective LICENSE, RESTRICT, USE, inherited eclasses and
source list, selected capture digests, every input and response file owner,
linked archive members and installed recipes. Review contacts and terms in
the individual files. Confirm the applicable license versions, preserve
notices and mark changes and dates. For covered object distribution, check
GPL v2 sections 2–3 and GPL v3 sections 5–6, including installation information
where applicable. Arrange access to the exact corresponding source with
editable inputs, patches, generators, build and installation scripts and
required dependency sources. Check LGPL relinking requirements separately.
Archive URLs and hashes alone do not establish source availability or rights.

### Private output SHA-256 values

These apply to the verified run with Python 3.13.15 and PyArrow 27.0.0.

```text
a9c3413a5b9ba27454e15664a04392aafdc32bc51e68db9f006091196795581b  owners.json
136c1cc2581be55fbd451e63d72b7d5904db19c966aa004b87cf8de80f7a3d98  members.json
```
