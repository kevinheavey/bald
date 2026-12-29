# PAM and libxcrypt shared inputs

From the checkout root with Bash, curl, zstd, Python 3.11+ and uv, use
fresh private directories outside Git. Allow 4 GB for the download and
uncompressed base. Only the first command after setting p needs dataset access.

```sh
p=scripts/gentoo-corpus/debug/shared_inputs/Pam
bash "$p/fetch.sh" /tmp/pam-mirror
uv run --with duckdb==2.0.1 python "$p/extract.py" /tmp/pam-mirror /tmp/pam-review
PAM_MIRROR=/tmp/pam-mirror uv run --with duckdb==2.0.1 python "$p/test_pam.py"
```

The pilot at kheavey/gentoo-linker-corpus revision
74401795299e7be1654b8dd0f72a8b41ab0f639e,
gentoo-debug/recovery-20261230/w001/part-01, supplies the pinned provenance.
Neither CPV is in that part's base recipes. Its provenance references earlier
release 40f33a94d8b040ddd770db6f50aab95fea256127. The three root indexes
downloaded at the requested revision match those recorded digests.
Join invocation inputs to objects by digest and size, requiring shared=true.
The other libcrypt digest a24274b7… is marked false even though four packages
use it. Do not infer ownership from basename or package count.

| Installed file under /usr/lib64 | Owner | Input occurrences | Packages |
| --- | --- | ---: | ---: |
| libpam.so.0.85.1 | sys-libs/pam-1.7.2 | 2098 | 133 |
| libpam_misc.so.0.82.1 | sys-libs/pam-1.7.2 | 94 | 20 |
| libcrypt.so.2.0.0 | sys-libs/libxcrypt-4.5.2-r1 | 6067 | 204 |

ownership.json preserves 13 path variants, link chains, hashes, pack ranges,
counts and installed CONTENTS digests. Compare both digest and exact path
before using a suggestion in a new capture. Each uncompressed pack range
matches the base file and installed owner record. The /lib64 root alias
is checked against the base only. The saved environments establish empty
PAM RESTRICT and libxcrypt test. Both archive lists match the sources index
at kheavey/gentoo-linker-corpus-sources revision
d816a027f196fc4fa25e17e3fa50815deac0e394. Archive bytes also match Gentoo
Manifest sizes, BLAKE2B and SHA512. The installed libxcrypt ebuild differs
only in KEYWORDS (~arm became arm). Both listed patches are hashed.
Patch application, generated files and exact linked compilation units
have not been reconstructed.

Merge only needed base-recipes.json rows and evidence.json owners with
independently reviewed recipes, target owners and capture packages. Keep
sources/ paths under review_notices.py --sources. Omit --public-part because
that option pins a different part. The empty packages map approves nothing.
The test uses a synthetic consumer to exercise the real reviewer.

Review PAM COPYING and Copyright, including the alternative GPL grant and
binary attribution clause. Review libxcrypt LICENSING and COPYING.LIB,
especially LGPL relinking, individual BSD variants, the SM3 permission,
CC0 references and Solar Designer fallback. The aclocal.m4 excerpt covers
the pkg.m4 build exception only. No library linking exception was assumed.
C excerpts select leading and attribution-related block comments in libpam,
libpam_internal, libpam_misc and libxcrypt's lib directory, including trailing
header grants. Check omissions, unrelated optional code, contact details,
source obligations and build-helper terms independently before any publication.
This private evidence provides no license clearance.
