# Wave 32 part 04 private target notices

Run from the checkout root with Python 3.11+ and curl. Keep both cache and
evidence outside Git. Use a fresh output directory each time.

```sh
p=scripts/gentoo-corpus/debug/pilot/wave32part04
work=$(mktemp -d)
python3 -B "$p/extract04.py" --fetch "$work/cache" "$work/review"
python3 -B "$p/extract04.py" "$work/cache" "$work/repeat"
diff -qr "$work/review" "$work/repeat"
WAVE32PART04_CACHE="$work/cache" python3 -B "$p/test_wave32part04.py" -v
```

The nine CPV, file, size, sha256 and license tuples were checked against
kheavey/gentoo-linker-corpus-sources at d816a027f196fc4fa25e17e3fa50815deac0e394,
sources.parquet SHA-256
`ced4198fb5053b630111b723e75ce6d7ec3384feeafb0659679c056392441e79`.
The extractor reuses part2 checksum and Manifest checks for distfiles and
ebuilds and compares literal LICENSE. Generic GPL-2 and GPL-3 come from
kheavey/gentoo-linker-corpus at 74401795299e7be1654b8dd0f72a8b41ab0f639e,
gentoo-debug/recovery-20261230/w001/part-01. Supply LGPL-2 separately
from gentoo/licenses in the sources snapshot. Both checksum lists are pinned.

Member names are relative to root. Optional line ranges are one-based,
inclusive and preserve raw bytes. Each inventory_sha256 pins sorted
`<full member sha256>  <relative name>\n` rows for selected members and
all .c, .h, .l and .y files. Private evidence.json retains individual
hashes and per-file gaps. Across 519 members, 368 selections cover 341
distinct files. Check all 178 code files without excerpts and 79 with
no terms marker in the excerpt. The marker search only prioritizes review.
A hit may be a reference or a partial grant. Check full files as needed.

In a separate scratch check, all 15 PATCHES files matched release SHA-256
and Manifest AUX rows. GNU patch -p1 in ebuild order preserved every
selection byte-for-byte. Before BOPM patches rename both configure.in
files to configure.ac and make the two src_prepare path substitutions in
bopm.conf.sample. This checks patch effects only. Builds, regeneration,
signatures, installed inputs and source distribution remain unverified.

## Handoff

Merge matching owners only and preserve review/sources/wave32part04 under
the review_notices.py sources root. Keep the private inventory for paths
that collapse to the same basename. Check contact details and encodings
before staging, especially bogofilter tests/wantcore.c, gom.h and LiveIce
headers. The public part supplies generic texts only. The integration test
uses synthetic effective licenses and expects two issues per target,
unknown RESTRICT and no selected records. Supply actual captures, effective
flags, installed owners and restrictions separately. No approvals here.

Read each targets.json review note. In particular,

* Bogosort bundles GNU Library GPL helpers. Confirm configured replacements.
* Bogofilter requests system GSL. Resolve GPL-3+ versus explicit v2 headers,
  selected database and version, generated lexer and bundled fallback code.
* Check gom's X selection for xvmixer terms and vsftpd's SSL selection
  against the permission repeated in LICENSE and COPYING.
* Review libnfnetlink Linux headers and differing GPL version language.
* Isync has 23 C/header SPDX WITH lines. mdconvert.c and four tst_ files
  omit the exception. The Debian OpenSSL statement differs from the
  advertising-clause condition in the upstream exception.
* BOPM links libopm statically. Verify actual parser generation, both
  inet.c permissions and whether either snprintf fallback was used.
* LiveIce Makefile.in lists encoders, mpeg, playlist, wav, controls,
  meta_data and url objects without selected file grants. Trace the
  borrowed code before relying on package terms.
* Compare sock.c with README and debian/copyright for version wording.
