# SSLBase installed evidence

Run from this directory with Python 3.11+, PyArrow 17+, GNU tar, zstd and
a fresh private cache outside Git. The adapter works offline after this
anonymous download. Keep the cache read-only during extraction.

```bash
set -euo pipefail
cache=$(mktemp -d)
h=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus
p=$h/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01
s=$h-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394
t=https://raw.githubusercontent.com/gentoo/gentoo/57dec8dc002a965c647f8d7acd4ffb459e7a31fc/dev-libs/openssl
fetch_sslbase() { curl -qfsSL --retry 3 "$1" -o "$cache/$2"; }
for f in SHA256SUMS provenance.json base-recipes.json invocations.parquet; do
    fetch_sslbase "$p/$f" "$f"
done
fetch_sslbase "$s/sources.parquet" index
fetch_sslbase "$s/SHA256SUMS" sums
fetch_sslbase "$s/gentoo/licenses/Apache-2.0" Apache-2.0
for f in Manifest openssl-3.5.9.ebuild; do fetch_sslbase "$t/$f" "$f"; done
for f in openssl-3.5.9.tar.gz{,.asc}; do
    bucket=$(printf %s "$f" | b2sum | cut -c1-2)
    fetch_sslbase "https://distfiles.gentoo.org/distfiles/$bucket/$f" "$f"
done
fetch_sslbase "$h/resolve/40f33a94d8b040ddd770db6f50aab95fea256127/data/pack-00004.tar" pack
echo "10f973f39de98d2f0b75c40f7f8d33f9e47397b85a4cc92b59595853a8351e7b  $cache/pack" | sha256sum -c -
tar xOf "$cache/pack" 856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843.zst | zstd -dc --long=27 > "$cache/base.tar"
python3 ssl_base.py "$cache" "$cache/stage"
SSLBASE_CACHE="$cache" python3 test_ssl_base.py -v
```

The printed SHA-256 of base-recipes.json is
`0876f7d412a49695b22ed94787a043cf5ef5a6f6cdb8c9f44a4afdf7fe49cd72`.
Use this recipe with review_metadata.py only for matching captures. Merge
the single owners entry from base-evidence.json into private evidence for
review_notices.py and retain the relative notice paths under --sources.
Discard partial stages on failure. Without SSLBASE_CACHE the tests skip the
public integration case.

## Observed scope and gaps

The installed dev-libs/openssl-3.5.9 CONTENTS and tar agree on these
/usr/lib64 links and their regular targets. Hashes cover resolved bytes.

| Link | Target | SHA-256 |
| --- | --- | --- |
| libssl.so | libssl.so.3 | 66b2293f54581715c6751b44af3e11deaf4652fbee7ab7acc1b1799fd219e883 |
| libcrypto.so | libcrypto.so.3 | 28ff11939c2abf901562fd4132fe7cbf91ab3a977f712a5533ea02ebc16f6b8c |

Neither pilot case uses these inputs. No pilot recipe exists for this CPV.
Match original capture paths, links and bytes independently. No other paths,
modules, consumers or ownership assignments are covered.

The installed ebuild matches the pinned Gentoo tree. Installed LICENSE is
Apache-2.0. USE includes asm and quic and omits test and verify-sig.
The ebuild's `!test? ( test )` agrees with installed and saved RESTRICT
`test`. Neither record lists fetch, mirror or bindist. The saved A contains
only openssl-3.5.9.tar.gz (53,279,637 bytes, SHA-256
`603f5602e2eef00d77fbd429d34dcd5822bb301757a1bc9cdb24c670f1eb859a`).
The sources index lacks this CPV and its checksums lack both distfiles.
The [upstream release](https://github.com/openssl/openssl/releases/tag/openssl-3.5.9)
and Gentoo mirror supplied identical archive and detached signature bytes.
Both match Manifest sizes, BLAKE2B and SHA-512. Signature authenticity,
reproducibility and completeness of corresponding source remain unverified.

The generic Gentoo text differs from upstream LICENSE.txt. Preserve both,
AUTHORS.md and ACKNOWLEDGEMENTS.md (a link to a live page). No top-level
NOTICE was found. Selected headers include Oracle and Nokia credits, KISA
and KTH terms, Richard Levitte's alternative terms and the assembly
generator's CRYPTOGAMS reference. These examples do not establish which
files entered the binaries. Review other headers, generated assembly,
the separately licensed bundled Perl Text-Template build tool, external
references and any consumer linking exceptions independently. No approval
or legal conclusion is supplied.
