# Wave 35 part 03 private notice evidence

Run from the checkout root with Python 3.11+, PyArrow 17+ and curl. Use a
trusted private directory outside Git. Each output path must be new.

```sh
umask 077
d=scripts/gentoo-corpus/debug
p="$d/pilot/wave35part03"
work=$(mktemp -d)
python3 -B "$p/extract.py" --fetch "$work/cache" "$work/review"
python3 -B "$p/extract.py" "$work/cache" "$work/replay"
diff -qr "$work/review" "$work/replay"
python3 -B "$p/test_wave35part03.py" "$work/cache" -v
```

Only `--fetch` downloads missing files, anonymously. A corrupt cache entry
fails in either mode. Keep both revision directories in the cache for offline
use. For separate source staging with the same verified inputs, run

```sh
python3 -B "$d/sources.py" --offline --cache "$work/cache" --out "$work/staged" \
  app-misc/klavaro-3.14 dev-libs/libgaminggear-0.15.1 \
  games-util/wxchtdecoder-1.5a-r3 media-sound/owntone-29.2 x11-misc/grsync-1.3.1
```

## Pins and checks

- `kheavey/gentoo-linker-corpus` at
  `74401795299e7be1654b8dd0f72a8b41ab0f639e`,
  `gentoo-debug/recovery-20261230/w001/part-01`. The SHA256SUMS digest is
  `a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd`.
  The pilot names Gentoo tree `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`.
  It covers fetchlog and genromfs. Neither recipe array contains these five
  CPVs. Its provenance pins the source revision, manifest and two main
  indexes. Its BSD, FDL-1.3, GPL-2, GPL-3 and LGPL-2.1 texts match byte for byte.
- `kheavey/gentoo-linker-corpus-sources` at
  `d816a027f196fc4fa25e17e3fa50815deac0e394`. The SHA256SUMS digest is
  `4a59b7efeca172f5aa8ed7882ae812cd8c213084ab82fc4decba748fa8b1e7f3`.
  `sources.Release` verifies SHA-256 on every read. The extractor checks
  all six configurations and five source rows, the literal ebuild LICENSE,
  and size, BLAKE2B and SHA512 in the DIST, EBUILD, AUX and MISC entries for
  these inputs. No target occurs in variants.parquet or problems.parquet.
  It follows the literal inherit lists through 13 eclasses. It never runs
  ebuilds, build helpers or upstream programs.

| CPV | LICENSE | Selected / regular members | Passages | Code without excerpts |
| --- | --- | ---: | ---: | ---: |
| app-misc/klavaro-3.14 | GPL-3+ | 119 / 327 | 162 | 1 |
| dev-libs/libgaminggear-0.15.1 | GPL-2 | 152 / 178 | 174 | 1 |
| games-util/wxchtdecoder-1.5a-r3 | GPL-2+ | 25 / 37 | 52 | 1 |
| media-sound/owntone-29.2 | GPL-2 | 182 / 344 | 325 | 101 |
| x11-misc/grsync-1.3.1 | GPL-2 | 42 / 65 | 87 | 4 |

Passages include 762 archive excerpts and 38 Gentoo excerpts. The ten
distinct Gentoo license texts are separate. Python 3.11 with PyArrow 17 and
Python 3.13 with PyArrow 27 produced identical outputs and SHA-256 digests.

```text
3dc83ac63781b8ea4286348e67dd069fc9a464ff6432ad443330b87403d34bfb  owners.json
7d348f93328753c102149e9a53c6ac109b9376c4e5dd4e00cbe985780bdbf43f  members.json
```

## Evidence layout

`targets.json` pins each archive and two maps of root-relative filenames to
SHA-256 hex digests of complete regular members. The hash of each map is the
SHA-256 of `json.dumps(hashes, sort_keys=True).encode()`. `members_sha256`
covers selected members and `inventory_sha256` covers all regular members.
The extractor reads them in archive order without unpacking. It rejects
duplicates, unexpected roots, unsafe paths, links and special files.

Range keys apply to space-separated names. `all` preserves a whole file.
`.Lfirst-last` uses inclusive one-based lines with original line endings.
`bytes start-end` uses zero-based offsets with an exclusive end and produces
`.Bstart-end` for the Klavaro PNG author and OwnTone's minified web credits.
The `gentoo` ranges are relative to the package directory, except `eclass/`
under the tree root. Labels replace nested slashes with `__` so the reviewer
keeps per-file context when displaying basenames.

`members.json` preserves both maps, excerpt digests by origin and range,
release paths, tree hashes and all indexed configurations. The single `use`
field is null for libgaminggear because both the normal and test rows exist.
`unselected` lists C/C++ code, headers, templates, lexer, grammar and gperf
inputs without excerpts. Inspect the entire inventory for other assets.
A selected file may provide only a credit, generator stamp or warning.

Use `owners.json` with `sources/` as the [reviewer's](../../review-notices.md)
source root. Merge only the relevant owners into a private review. Omit
`--public-part` because that option pins an older pilot. Additional texts
are comparison material. The original terms are in the excerpts and the
`exceptions` notes become private warnings. The empty `packages` map selects
nothing. The test supplies synthetic LICENSE rows and expects missing records
and unknown RESTRICT for all five targets. It checks every excerpt against
the originals and requires review with every redistribution flag false.

## Outstanding review

- **Klavaro** has 28 GPL v3-or-later C and header notices. Reconcile the
  Glade copyright and version label, AppStream CC0 and GFDL references,
  five GPL 2.0 SVGs, PNGs, lessons and translations. Check which helpers
  `eautoreconf` replaced and the different Libtool exception scopes.
- **libgaminggear** has 125 v2-or-later banners. Review the Linux 3.8
  GPLv2 table, device descriptors, Silk CC BY 3.0 credits, unmarked
  libnotify probe, generated marshallers and actual library and tool inputs.
- **wxchtdecoder** has 14 v2-or-later banners, v2 in `docs/license.txt`
  and v3 in `COPYING`. Match the actual wxGTK 3.2 GTK3 library and any
  wxWindows exception separately. Check the sample and support files.
- **OwnTone** needs particular attention to Intel's L-GPL 2.1 wrapper,
  Numerical Recipes and GLib, libevent and libevhtp terms, pairing credits,
  MIT components, librespot-golang credits and GPL code inside librespot-c.
  Check the eight Bison skeleton exceptions separately from the grammars.
  There are 42 generated protobuf C files and headers, 40 with source stamps,
  and no `.proto` files. Obtain the inputs and generation instructions.
  Check the web client's preferred source and third-party terms. Five PNGs
  carry a compressed IPTC credit of `RFG`. The tests verify the tag and the
  private notes flag the filenames for identification. Confirm which
  optional components and generated files entered the build.
- **Grsync** directs attribution to the About dialog in `callbacks.c`.
  Trace the external session patch, unmarked main and headers, batch
  script, translations and Army Research Laboratory helper terms. Indexed
  GTK3 skips the GTK2 edit. Check actual GTK and rsync usage.

In a separate scratch check, all three libgaminggear patches in ebuild
order and the wxGTK patch applied with `patch -p1 --fuzz=0`. Those patches
and OwnTone's three configuration edits with empty EPREFIX left every
selected passage unchanged. This checks only those edits.

Before distribution, match actual captures, effective LICENSE and RESTRICT,
USE, modifications, generated inputs, linked members and installed owners.
Review contacts, file-specific permissions and any relinking requirements.
Retain and provide complete corresponding source for covered objects,
including dependencies, exact distfiles, recipe directories, patches,
eclasses, preferred sources and build and installation scripts. Source
staging alone cannot establish completeness. No approvals are supplied.
