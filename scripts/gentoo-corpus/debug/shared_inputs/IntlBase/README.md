# IntlBase installed evidence

This offline adapter stages private evidence for three installed packages.
The pilot supplies provenance. None of the three is in its base recipes.
Keep outputs outside Git and discard partial output on error.

## Reproduce

Use Python 3.11+ with PyArrow 17+, curl and zstd. In a fresh scratch directory
fetch these public inputs without authentication. The byte range comes from
the root objects.parquet row for the pilot base SHA-256 (index SHA-256
`0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42`).
The adapter checks the decompressed object, not the rest of the pack.

```bash
set -eo pipefail
hub=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus
r=$hub/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
s=$hub-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394
p=$r/gentoo-debug/recovery-20261230/w001/part-01
for f in SHA256SUMS provenance.json; do curl -qfsSLO "$p/$f"; done
curl -qfsSL -r 512-492624921 "$r/data/pack-00004.tar" | zstd -dc > base.tar
curl -qfsSL "$s/SHA256SUMS" -o srcsums
curl -qfsSLO "$s/sources.parquet"
for f in 74/libunistring-1.4.2.tar.xz 6c/libidn2-2.3.8.tar.gz c4/libnsl-2.0.1.tar.xz; do
    curl -qfsSLO "$s/distfiles/$f"
done
for f in licenses/{BSD,FDL-1.2,GPL-2,GPL-3,LGPL-2.1,LGPL-3,unicode} \
    eclass/{out-of-source-utils,multibuild,toolchain-funcs,multilib,multilib-build,multilib-minimal,libtool,eapi9-pipestatus,verify-sig,preserve-libs}.eclass \
    dev-libs/libunistring/{libunistring-1.4.2.ebuild,files/libunistring-1.4.2-nodocs.patch} \
    net-dns/libidn2/libidn2-2.3.8.ebuild net-libs/libnsl/libnsl-2.0.1.ebuild; do
    curl -qfsSL --create-dirs "$s/gentoo/$f" -o "gentoo/$f"
done
```

From this script directory, set INTL_BASE_INPUTS to the scratch directory.

```bash
python3 intl_base.py --inputs "$INTL_BASE_INPUTS" --out "$INTL_BASE_INPUTS/stage"
INTL_BASE_INPUTS="$INTL_BASE_INPUTS" python3 test_intl_base.py
```

Use the printed SHA-256 and base-recipes.json with review_metadata.py's
--base-recipes. Merge only relevant base-evidence.json owners into separate
notice evidence and use the stage as a source of files for review_notices.py.
The integration test checks both JSON digests including the hashes of
21 upstream excerpts or files, generic terms, eclasses and the nodocs patch.

## Observed evidence and gaps

Each real file below also has unversioned and major-version links under
/usr/lib64. CONTENTS names both targets directly. The adapter checks each
link and the regular file's Portage MD5, then records SHA-256 for resolved
bytes. Exclude libnsl.so.1. No capture paths or generated objects are inferred.

| Installed owner | Real file | Source archive SHA-256 |
| --- | --- | --- |
| dev-libs/libunistring-1.4.2 | libunistring.so.5.2.1 | 5b46e74377ed7409c5b75e7a96f95377b095623b689d8522620927964a41499c |
| net-dns/libidn2-2.3.8 | libidn2.so.0.4.0 | f557911bf6171621e1f72ff35f5b1825bb35b52ed45325dcdee931e5d3c0787a |
| net-libs/libnsl-2.0.1 | libnsl.so.3.0.0 | 5c9e470b232a7acd3433491ac5221b4832f0c71318618dc6aa04dd05ffcd8fd9 |

Each saved environment declares empty RESTRICT, one archive and amd64
ABI use. CFLAGS and CXXFLAGS are -O2 -pipe. No static-libs, doc or verify-sig
USE flag is enabled. Only libidn2 enables nls. Installed ebuilds remain in
base.tar at the reported VDB paths. The source release matches libunistring,
changes KEYWORDS for libidn2 and changes KEYWORDS and the copyright year
for libnsl. Release eclass availability does not establish historical identity.
No patch application, build reproduction or capture comparison was performed.

* Libunistring's README distinguishes library alternatives from the manual.
  Check the FSF and contributor credits and individual gnulib headers.
  The manual says FDL 1.2 or later or GPL 3 or later. Gentoo lists FDL-1.2
  without a plus. The selected u8-strlen.c header says LGPL 2.1 or later.
* Libidn2 separates the library from GPL tools and Unicode tables. Preserve
  Josefsson and Ruehsen credits, Costello's separate Punycode conditions and
  COPYING.unicode alongside Gentoo's unicode text.
* Libnsl's AUTHORS is empty. Check Kukuk's LGPL version 2.1 wording against
  Gentoo's LGPL-2.1+, the FSF header and Oracle's specific BSD terms.

Header selection is partial. Check other file-specific terms, exceptions,
attribution and source completeness independently. No approvals are issued.
