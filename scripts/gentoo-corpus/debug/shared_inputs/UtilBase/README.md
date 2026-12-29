# UtilBase private evidence

Run offline with Python 3.11+ and PyArrow 17+. Keep the mirror and a fresh
output directory outside Git. From this directory run

```sh
python3 extract_utilbase.py "$mirror" "$out"
UTILBASE_ROOT="$mirror" python3 test_utilbase.py
```

For the mirror, use the public
[dataset](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e)
and [sources](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394).
Use the linked revisions with Hugging Face's `resolve` URLs.

* At mirror root put SHA256SUMS, provenance.json and invocations.parquet
  from `gentoo-debug/recovery-20261230/w001/part-01`. Rename the dataset
  root objects.parquet to release.parquet. Verify data/pack-00004.tar
  against provenance.json and use `tar -xOf pack-00004.tar | zstd -dc > base.tar`.
  The extractor hashes the uncompressed tar before reading installed records.
* Under src/ preserve source repository paths for SHA256SUMS,
  sources.parquet, distfiles/e2/util-linux-2.42.3.tar.xz,
  gentoo/sys-apps/util-linux/{Manifest,util-linux-2.42.3.ebuild,files/*}
  and gentoo/licenses/{GPL-1,GPL-2,GPL-3,LGPL-2.1,MIT,BSD,BSD-2,BSD-4,EUPL-1.2,public-domain}.
  The ebuild's five patches and four auxiliary files are checked byte for
  byte. Archive size and SHA-256 come from the release index. BLAKE2B and
  SHA512 come from the package Manifest.

The printed digest covers base-recipes.json for review_metadata.py.
Use only the selected entry from base-evidence.json's owners map with
review_notices.py and preserve paths under `--sources` relative to the
output directory. Supply capture and target evidence separately. The
shared helpers' public-part defaults pin an older pilot. Discard partial
output on failure.

## Scope and gaps

The two pilot cases do not identify sys-apps/util-linux-2.42.3 as an
input owner. The inventory checks installed ELF bytes, symlink targets
and the package CONTENTS records. Release index matches are by digest.
Verify exact capture paths, aliases and bytes independently before assigning
any input. No case selections or redistribution decisions are supplied.

README.licensing describes mixed terms. Preserve AUTHORS, COPYING, the
five library COPYING files, Documentation/licenses texts and leading
copyright or license comments from library, common lib and include sources.
For example libuuid/src/gen_uuid.c names Theodore Ts'o and retains the
permission and disclaimer. The libsmartcols filter-parser.c and .h headers
include the GNU Bison special exception. Check its applicability separately.
The header selection is deliberately broad and cannot establish the exact
compiled file set or exhaustive attribution. The extractor checks the
saved build metadata without executing it. It does not replay patches,
reconstruct generated files or verify a matching rebuild.

## Verified release objects

Place each decompressed range at `$mirror/shared/SHA256` using the digest
as filename. Ranges below are inclusive bytes of dataset root data packs.
For example use `curl -qfsSL -r 152518656-152535398 "$url/data/pack-00002.tar" | zstd -dc > "$mirror/shared/$digest"`
with url ending in `/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e`.

| /usr/lib64 file | Pack | Range | SHA-256 |
| --- | --- | --- | --- |
| libuuid.so.1.3.0 | 00002 | 152518656-152535398 | 3a1f3f809e52b2fb1859796a4626968ab1c91e44591aefcf46d7c4809beb7c01 |
| libmount.so.1.1.0 | 00002 | 162371584-162616424 | 3c33189d4b428a12271c70067cfd31566d90bbdff6e0c6e15231eb0756858336 |
| libblkid.so.1.1.0 | 00007 | 121437184-121631283 | b69487a73c4b6f2e8b26976080380f5b1c62cd8574d8514dbd64654ec30a67ed |

The three shared objects each have .so and .so.1 aliases. libfdisk.so.1.1.0
has a single-package index match, and libsmartcols.so.1.1.0 has no index
match. Both remain outside shared_paths. RESTRICT is test in the installed
record and saved environment, consistent with disabled USE test and the
ebuild's conditional. The installed archive list contains only the verified
util-linux-2.42.3.tar.xz (SHA-256
`66ac7c0e725278eb2b039e3104f2c91119341d941b41bac7a285c695f940bd57`).
