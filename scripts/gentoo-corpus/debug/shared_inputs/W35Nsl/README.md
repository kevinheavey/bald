# Private libnsl input review

Use this adapter for `net-libs/libnsl-2.0.1` only. The installed base library
is the shared input in 4,372 release cases across 169 packages. **Neither
pilot case uses it.** The release target with the same package version
supplied a different binary. No capture decisions or redistribution approvals
are generated.

## Reproduce

From the checkout root with Bash, curl, GNU tar, zstd, sha256sum and uv,
allow about 770 MB of anonymous downloads and 4 GB of scratch space.
Use a new private directory outside Git. Treat the completed cache as
immutable. The extractor runs offline and never evaluates saved environments
or executes the archives.

```bash
set -euo pipefail
umask 077
p=scripts/gentoo-corpus/debug/shared_inputs/W35Nsl
work=$(mktemp -d)
uv venv --python 3.13 "$work/env"
uv pip install --python "$work/env/bin/python" pyarrow==27.0.0 pyelftools==0.33 zstandard==0.26.0
bash "$p/fetch.sh" "$work/cache"
"$work/env/bin/python" -B "$p/owner_nsl.py" "$work/cache" "$work/review"
W35NSL_CACHE="$work/cache" "$work/env/bin/python" -B "$p/test_owner_nsl.py" -v
```

Without `W35NSL_CACHE` only the public integration test skips. The extractor
prints the SHA-256 of `base-recipes.json`. Use a fresh output each time.
Discard any partial files after an I/O error.

| Private output | SHA-256 |
| --- | --- |
| base-recipes.json | `32cf4f40d172241a969c16697c1b974fb47f41cba42b3c066373f35c38c41ad6` |
| evidence.json | `d985aa571bad6745fe45a2ae0a317c5a2100339798ed33d7838f4a1f95aa69f8` |
| references.json | `197a86027a5db540cb0f10265b47efddd3f26a79fbfc1435e52944a4321b8a69` |

The [pilot](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01)
pins the base and provenance. Its earlier release reference is
`40f33a94d8b040ddd770db6f50aab95fea256127`. The extractor verifies the
root files fetched at `74401795299e7be1654b8dd0f72a8b41ab0f639e` against
those hashes and the root manifest. It checks all of pack 00004 and
base.tar. For packs 00000 and 00147 it checks just the pinned ranges,
including tar member names, offsets and sizes, then verifies each
decompressed object's length and SHA-256 against the release index.

## Two installations

Both `/usr/lib64/libnsl.so` and `/usr/lib64/libnsl.so.3` point directly to
`libnsl.so.3.0.0`. The installed package records and ELF agree on SONAME
`libnsl.so.3`. Both libraries export all 43 functions in `src/libnsl.map`
at `LIBNSL_2.0`.

| Evidence | Bytes | SHA-256 |
| --- | ---: | --- |
| Base ELF and shared input | 30,648 | `01a9e64f2b24779125cc00c4c023ab370996625cd6afe05e5025891fe99473ab` |
| Release target GPKG's ELF | 28,496 | `cb0f0bc11510341ac75821c8d05376792ecb20a91e559a7bd3480e9b05b80466` |
| Recorded release link output | 33,960 | `d20d3b7566872a0d375811a3afafc9e244d5994d7b8bdabd335dd6f68479937f` |

* The base object's Portage CONTENTS line 12 and symlinks on lines 20–21
  agree with the archive. The extractor checks unique VDB claims, MD5
  consistency, resolved bytes and each observed symlink chain. Exclude
  `libnsl.so.1` (glibc). The ebuild's preservation rule mentions
  `libnsl.so.2`, absent here.
* The runtime index maps release case `2feabffea7702626ef19cfc7` to the
  installed path. Its successful x86-64 LLD shared link and the target
  image have build ID `2d4aacb0a9cdc8b6df03e2a20a4755d3ce4a7ff0`.
  The uninstalled output hash comes from the invocation record. No
  byte comparison or installation replay was performed for that output.
  The other ten libnsl links are configure probes. Only the base lists
  `ld-linux-x86-64.so.2` alongside `libtirpc.so.3` and `libc.so.6`.

| Raw release input path | Occurrences |
| --- | ---: |
| `/usr/lib64/libnsl.so` | 4,220 |
| `/usr/lib/gcc/x86_64-pc-linux-gnu/16/../../../../lib64/libnsl.so` | 94 |
| `//usr/lib64/libnsl.so` | 52 |
| `/lib64/libnsl.so` | 6 |

The 169 full-build package snapshots match the base on slot, USE,
BUILD_TIME and BINPKGMD5. They cannot establish a test build's installed
state. `references.json` retains each release ID, consumer, spelling,
origin, exit and role. Counts include 2,594 configure probes, 802 shipped
links, 590 build-internal links and 386 tests, including 313 failed links
overall. An observed input alone does not establish runtime use.

## Source and attribution checks

The [source release](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394)
has one matching configuration, one archive and no variant row.
`distfiles/c4/libnsl-2.0.1.tar.xz` is 281,892 bytes, SHA-256
`5c9e470b232a7acd3433491ac5221b4832f0c71318618dc6aa04dd05ffcd8fd9`.
The extractor checks the package Manifest's length, BLAKE2B and SHA512
for the archive, ebuild, metadata.xml and the 1.3.0 rpath patch.
The 2.0.1 ebuild does not name that patch.
It checks the seven inherited eclasses at the release tree. Both saved
environments select this archive and explicitly declare empty RESTRICT
despite absent RESTRICT files. Both use `-O2 -pipe`, slot `0/3` and
`abi_x86_64 amd64 elibc_glibc kernel_linux` without `static-libs`.

The GPKG ebuild matches the source configuration. The base ebuild differs
only in the copyright year and KEYWORDS. These optional anonymous checks
compare the upstream release and mirror with the pinned archive, both
ebuilds with public Gentoo copies, and the two DIST lines.

```bash
set -euo pipefail
src="$work/cache/src"
package="$src/gentoo/net-libs/libnsl"
file=libnsl-2.0.1.tar.xz
release=https://github.com/thkukuk/libnsl/releases/download/v2.0.1
mirror=https://distfiles.gentoo.org/distfiles/c4
tree=https://raw.githubusercontent.com/gentoo/gentoo
old=$tree/348e09172f95b0ff3dc2334931e62a8c9ef4ef14/net-libs/libnsl
new=$tree/57dec8dc002a965c647f8d7acd4ffb459e7a31fc/net-libs/libnsl
for url in "$release" "$mirror"; do
    curl -qfsSL "$url/$file" | cmp - "$src/distfiles/c4/$file"
done
ebuild=libnsl-2.0.1.ebuild
curl -qfsSL "$new/$ebuild" | cmp - "$package/$ebuild"
tar -xOf "$work/cache/base.tar" "./var/db/pkg/net-libs/libnsl-2.0.1/$ebuild" > "$work/base.ebuild"
curl -qfsSL "$old/$ebuild" | cmp - "$work/base.ebuild"
curl -qfsSL "$old/Manifest" | grep -F "DIST $file " > "$work/old.dist"
grep -F "DIST $file " "$package/Manifest" | cmp - "$work/old.dist"
```

The earlier commit is a byte match. The base lacks REPO_REVISIONS.
Its historical tree and build-time eclass versions remain unknown.
The inherited names agree, though their order differs. Both installations
match the upstream seven RPC interface files and the decompressed README
and NEWS. For the release target, every one of the 15 direct package
objects has an ELF STT_FILE name matching the corresponding C filename
in `src/Makefile.am`. The captured version script matches the archive
exactly. These checks cannot establish the exact source bytes compiled
into either library. No patch replay, rebuild or signature verification
was performed.

## Reviewer handoff

* For [metadata](../../review-metadata.md), pass the digest above and
  `$work/review/base-recipes.json` via `--base-recipes SHA256 PATH`
  only after matching the installed build. The recipe uses the base
  ebuild and environment digests. Keep the GPKG evidence separate.
* For [notice review](../../review-notices.md), merge the needed
  `evidence.json` owner into a private copy alongside independently
  checked targets and capture records. Use `$work/review` as
  `--sources` or preserve its `W35Nsl/` subtree. Omit `--public-part`
  since that option pins an older pilot. The integration test leaves
  a dummy target deliberately uncovered. The extractor keeps `packages`
  empty and `redistributable` false.
* Match each new capture's exact path, links, size, bytes and installed
  metadata separately. Release case IDs cannot substitute for raw capture
  digests. No private capture, debug role, DWARF check, host scan,
  application test or replay is supplied.

Keep the exact Gentoo expression `LGPL-2.1+ BSD`. The two generic terms
match the pilot notice digests. Retain upstream COPYING separately and
review Kukuk's “in version 2.1” grant against the plus and the FSF
later-version wording in `ypclnt.h`. Preserve Kukuk's modification credit
in `yp_xdr.c` and Oracle's specific conditions and disclaimer there and in
`ypupd.h`, `yp.x` and `yppasswd.x`. The BSD template contains placeholders.

The 25 upstream items include the original COPYING, README and NEWS,
two Makefile credits and consecutive opening comments from the 15 C files,
`internal.h` and five RPC files. AUTHORS is empty. Four headers lack a
leading grant, including two identified as rpcgen output. Check their
origin, any omitted notices, build helpers, generated files, dependencies,
contact details, LGPL relinking and corresponding source duties separately.
No special linking exception or clearance is assumed.
