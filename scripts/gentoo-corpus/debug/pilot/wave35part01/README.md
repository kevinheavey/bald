# Wave 35 part 01 private notice evidence

Use Python 3.11+ with PyArrow 17+, curl for the public pilot downloads and GNU
patch for the integration tests. Run from the Bald root. Choose trusted private
scratch space outside Git for the cache, outputs, tests and logs.

```sh
set -eu
umask 077
p=scripts/gentoo-corpus/debug/pilot/wave35part01
work=$(mktemp -d)
python3 -B "$p/extract.py" --fetch "$work/cache" "$work/online"
python3 -B "$p/extract.py" "$work/cache" "$work/offline"
diff -qr "$work/online" "$work/offline"
python3 -B "$p/test_wave35part01.py" "$work/cache" -v
```

Each output directory must be new. `--fetch` fills missing cache entries
anonymously. Corrupt entries fail verification in both modes. For offline use,
take the populated cache, including the pilot files, Gentoo texts and direct
eclasses. Omitting the cache argument to the test script runs only the small
synthetic tests. The extractor never runs an ebuild or unpacks a tar tree.

## Pinned inputs

* [sources.py](../../sources.py) verifies `kheavey/gentoo-linker-corpus-sources`
  at `d816a027f196fc4fa25e17e3fa50815deac0e394`. The SHA-256 of `SHA256SUMS`
  is `4a59b7efeca172f5aa8ed7882ae812cd8c213084ab82fc4decba748fa8b1e7f3`.
  The two Parquet indexes bind each configuration to an ebuild and distfiles.
  Each source row and the literal ebuild assignment must match the exact
  `LICENSE` in [targets.json](targets.json). Gentoo Manifests independently
  check size, BLAKE2B and SHA512 for DIST, EBUILD, AUX and MISC entries used
  here. The extractor also checks the direct `inherit` lists and eclass hashes.
* The public `kheavey/gentoo-linker-corpus` pilot uses revision
  `74401795299e7be1654b8dd0f72a8b41ab0f639e` and
  `gentoo-debug/recovery-20261230/w001/part-01`. Its `SHA256SUMS` digest is
  `a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd`.
  Its targets are fetchlog and genromfs. None of our five CPVs occurs in
  either recipe list. BSD, GPL-2, GPL-3, LGPL-2.1 and LGPL-3 match the pinned
  Gentoo texts byte for byte. The pilot cannot establish our capture owners.

## What to review

| CPV | Ebuild LICENSE | USE rows | Distfiles | Regular members | Upstream excerpts | Unselected code files |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| app-admin/btrfs-assistant-3.0.0 | GPL-3 | 2 | 1 | 131 | 3 | 77 |
| dev-cpp/atkmm-2.36.3 | LGPL-2.1+ | 2 | 1 | 405 | 139 | 23 |
| games-engines/scummvm-tools-2.7.0_p1-r1 | GPL-3+ LGPL-2+ MIT | 1 | 3 | 657 | 426 | 63 |
| media-plugins/gst-plugins-libnice-0.1.24 | &#124;&#124; ( MPL-1.1 LGPL-2.1 ) | 2 | 1 | 185 | 16 | 5 |
| sci-calculators/galculator-2.1.5_pre20150928 | GPL-2+ | 1 | 1 | 111 | 43 | 2 |

`members.json` records the original SHA-256 of every regular member of six
tarballs, plus recipe and archive hashes, indexed USE, selections and source
obligations. Each `members_sha256` in the specification pins the SHA-256 of
Python `json.dumps(hashes, sort_keys=True).encode()` where `hashes` maps names
relative to the archive root to full member SHA-256 hex digests. The standalone
512-pixel PNG is verified as a distfile. No image is emitted.

Range keys are `all`, one-based inclusive line pairs, or `Bstart-end` byte
offsets with zero-based start and exclusive end. Spaces separate ranges and
names. A list accommodates names with spaces. Explicit selections override
the first marked block comment starting within 40 lines of a code or HTML
file. Generated wrappers also retain their generator line. Every excerpt
keeps its original bytes. Output basenames include the tar root and replace
slashes with `__` so the combined notice preserves file identity.

* `excerpts` maps each selected file and range to its exact path and SHA-256
  under `sources/`. These 627 pieces include Gentoo patch credits. The reviewer
  also receives 12 distinct Gentoo license texts, including both alternatives
  and supplemental terms. Keep the project-specific wording. Gentoo's MIT
  template includes a bracketed X11 clause absent from Petka and its MPL-1.1
  text appends Netscape amendments absent from libnice's `COPYING.MPL`.
* `source_only` records 488 supplemental pieces, including build context,
  platform resources, catalogs and notices outside the primary component.
  Four Windows excerpts contain non-UTF-8 bytes. Check the applicable pieces
  before including source trees, resources or additional components.
* `unselected` lists 170 files without a selected excerpt across the C/C++,
  header, template and lex suffixes in `CODE`. Check them against actual build
  inputs. Even selected passages can be just credits or cross-references.

### Package findings

* **Btrfs Assistant** has an AppStream GPL-3.0-or-later tag and CC0 metadata.
  The GPL appendix credits Garuda Linux / Applications. All 66 program and
  11 test code files lack individual banners. The GUI and
  privileged helper both compile CLI sources. The 3.0.0 changelog and both
  CMake version definitions (1.5) disagree. The ebuild's `-Werror ` edit
  has no literal match. Reconcile each link, Qt-generated inputs, static
  libraries, resource rights, install scripts and any GPLv3 installation
  information.
* **atkmm** has matching notice bytes across 40 template and generated pairs.
  Check the 20 private headers, `wrap_init.cc`, two config templates and actual
  generation mode. Retain preferred inputs and verify the LGPL shared-library
  or relinking route. Keep the GPL tools, pangomm-derived build files and
  documentation terms distinct. Neither indexed configuration enables gtk-doc.
* **ScummVM Tools** has 630 upstream and 27 Debian members. Resolve the 23
  references to a separate ScummVM COPYRIGHT, all Lua modifications including
  `ltask.o`, BSD-2, Boost, Petka and other third-party credits. Check the
  Autoconf exception against the custom configure script and reconcile Debian's
  CxxTest and FreeSCI labels with the bundled terms. The Artifex credit is for
  the 128-pixel icon's ICC profile. Artwork and game-derived test data still
  need independent clearance.
* **gst-plugins-libnice** builds three plugin sources against installed nice
  after the Meson patch. Keep both license paths open. Verify the copied
  buffer-list code, the installed library owner and the applicable MPL 1.1
  modification availability periods or LGPL 2.1 source and relinking terms.
* **Galculator** has 17 GPL-2-or-later banners with a GNU Library GPL warranty
  reference. Trace the GTK tutorial and menu code, Flex manual rules, generated
  scanner, `g_real.h`, quadmath and artwork. All 42 catalogs have CLI and About
  credits in the source strings. Of those, 31 and 35 respectively have
  nonempty translations. Keep the snapshot, patches and `eautoreconf` inputs.

The focused tests reconstruct every excerpt, compare all hashes, apply four
Gentoo patches and the six Debian series patches in order with zero fuzz,
then check that the selected notices survive. Line ranges always describe
the original inputs. Offsets are allowed. This does not reproduce Portage
phases, generated files or link commands.

## Draft handoff

Use [review_notices.py](../../review-notices.md) with `--sources OUT/sources`
and `--evidence OUT/owners.json` for these owners. Omit `--public-part`, which
pins a different pilot. The tests use synthetic LICENSE rows and expect only
`no selected records` and `unknown RESTRICT` for every CPV. The empty
`packages` map selects nothing. No approvals are supplied.

For real reviews merge the applicable owner entries with verified recipes,
installed owners and exact input and response-file records. Check effective
LICENSE and RESTRICT, every exception and source obligation, patch provenance,
complete corresponding source, changes and dates, build scripts, transitive
dependencies, contacts and private paths. Retain the private cache for that
review. The extracted snippets alone cannot supply corresponding source.
