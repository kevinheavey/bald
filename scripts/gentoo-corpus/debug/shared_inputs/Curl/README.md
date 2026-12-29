# Shared libcurl evidence

Run in Bash from this directory with Python 3.11+, PyArrow, zstandard,
curl, tar and zstd. Use private scratch space outside Git (about 3 GB).
The downloads are anonymous. All extraction and tests work offline after
the first block.

```bash
set -euo pipefail
export CURL_FIXTURE=$(mktemp -d)
(
  cd "$CURL_FIXTURE"
  b=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
  p=$b/gentoo-debug/recovery-20261230/w001/part-01
  s=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394
  g=https://raw.githubusercontent.com/gentoo/gentoo/b5d71eed0fe7ca5a73fdde41deb3c9646cf693f4/net-misc/curl
  for f in SHA256SUMS provenance.json; do curl -qfsSL "$p/$f" -o "$f"; done
  for f in objects invocations licenses; do
    curl -qfsSL "$b/$f.parquet" -o "root-$f.parquet"
  done
  curl -qfsSL "$b/data/pack-00004.tar" -o base.pack
  echo '10f973f39de98d2f0b75c40f7f8d33f9e47397b85a4cc92b59595853a8351e7b  base.pack' | sha256sum -c -
  tar -xOf base.pack | zstd -dc > base.tar
  curl -qfsSL -r 28352512-28776261 "$b/data/pack-00007.tar" -o obj.zst
  curl -qfsSL "$s/sources.parquet" -o src.parquet
  curl -qfsSL "$s/SHA256SUMS" -o src-sums
  for f in BSD curl ISC; do curl -qfsSL "$s/gentoo/licenses/$f" -o "$f"; done
  curl -qfsSL https://curl.se/download/curl-8.23.0.tar.xz -o curl.tar.xz
  mkdir match
  for f in Manifest curl-8.23.0-r1.ebuild files/curl-{prefix-6,respect-cflags-3,8.23.0-alive-checks}.patch; do
    curl -qfsSL "$g/$f" -o "match/${f##*/}"
  done
)
```

```bash
python3 -B test_curl.py
python3 -B extract.py "$CURL_FIXTURE" "$CURL_FIXTURE/draft"
```

The pilot has no Curl input. Its pinned manifest and provenance authenticate
the base digest and root index hashes used here. The root objects index marks
982cd519891785e185fdd156555c3d033fa66a6f70263bac495980cf32a91765 shared
across 215 packages. Its 881136 bytes match the base's /usr/lib64/libcurl.so.4.8.0
and installed CONTENTS digest. Both libcurl.so and libcurl.so.4 point there.
Keep all four raw spellings in ownership.json, including the double slash
and GCC traversal. The other same-CPV digest beginning 67571d87 has eight
references and shared=false. Never assign by path alone.

Merge evidence.json's owner and base-recipes.json with independently
reviewed rows. Supply sources/ to review_notices.py and omit --public-part
(the reviewer pins an older pilot). The 2921 release case IDs in
ownership.json are lookup aids. Match original captures by exact path,
owner and object digest before filling packages with raw capture hashes.
No capture choices or approvals are supplied.

The pinned sources index lacks this CPV. The installed environment selects
only curl-8.23.0.tar.xz. Check its size, BLAKE2B and SHA512 against the
matching Gentoo Manifest. The installed REPO_REVISIONS is empty. The
fallback commit has an identical ebuild and three pinned patch candidates.
The pilot tree 57dec8dc002a965c647f8d7acd4ffb459e7a31fc also lists
curl-mbedtls-pkgconfig.patch, absent from the installed ebuild. Exact
patch application, build reproduction and signature verification remain open.

Retain the 2026 COPYING alongside the older Gentoo curl template, THANKS,
C/header credits (including optional backends), both ISC notices and the
MD4/MD5 public-domain dedications with alternate grants. Check linked code,
conditional BSD-4, generated files, third-party terms, attribution completeness
and contact details manually. No special linking exception is assumed.
This is private evidence only. No redistribution clearance.
