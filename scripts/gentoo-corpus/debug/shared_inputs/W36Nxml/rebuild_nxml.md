# Independent checks of the libnxml release

These checks used private scratch space. The [extractor](README.md)
needs neither a build guest nor a complete runtime download. These are
observations from fresh local builds. No original private campaign records
were available.

## Upstream checks

The tag ref, archive PAX comment and downloaded bytes agreed when checked.
Only the immutable hashes in the recovery guide identify the tested bytes.
From the same checkout and shell as the extractor, use Bash and pipefail.

```sh
set -eo pipefail
file=$work/cache/src/distfiles/9e/libnxml-0.18.6.tar.gz
curl -qfsSL --proto '=https' https://github.com/bakulf/libnxml/archive/refs/tags/0.18.6.tar.gz | cmp - "$file"
curl -qfsSL --proto '=https' https://distfiles.gentoo.org/distfiles/9e/libnxml-0.18.6.tar.gz | cmp - "$file"
tree=57dec8dc002a965c647f8d7acd4ffb459e7a31fc
curl -qfsSL --proto '=https' "https://codeload.github.com/gentoo/gentoo/tar.gz/$tree" -o "$work/tree.tgz"
echo "a7a45c78c6961a6fd90fae0e8f034ba3a60c0baaafbdd5ddaf88cd9af6ab6ce0  $work/tree.tgz" | sha256sum -c -
(
  cd "$work/cache/src/gentoo"
  for path in net-libs/libnxml/{libnxml-0.18.6.ebuild,metadata.xml} \
      eclass/{gnuconfig,toolchain-funcs,libtool,autotools}.eclass licenses/{LGPL-2,LGPL-2.1}; do
    tar -xOzf "$work/tree.tgz" "gentoo-$tree/$path" | cmp - "$path"
  done
  tar -xOzf "$work/tree.tgz" "gentoo-$tree/net-libs/libnxml/Manifest" |
    diff -u <(grep '^DIST ' net-libs/libnxml/Manifest) -
)
```

The Git tree has a thin Manifest. The release system and sources dataset
have the additional EBUILD and MISC records. The release system’s cached
ebuild and eclass MD5 identifiers also matched the checked files.

## Local build protocol and fixture layout

1. Obtain the [reference runtime](../../retry-plan.md) from the pinned
   corpus. Verify pack 00004 SHA-256
   `10f973f39de98d2f0b75c40f7f8d33f9e47397b85a4cc92b59595853a8351e7b`
   and uncompressed base.tar SHA-256
   `856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843`.
   Retain a separate clean extracted base for replay. For the build use a
   disposable Linux x86-64 guest with networking disabled, no host mounts
   or secrets, 4 GiB RAM and a 512-process limit. We used a local Docker
   import of this base and its existing Gentoo tree, checking the selected
   files against the published ones. The base lacked the libnxml VDB entry
   and library.
2. In `/seed` use the verified pilot’s `build/{configure,compile,capture}.sh`
   and the checkout’s `scripts/gentoo-corpus/{collect,ld-capture}.py`
   after comparing the latter to `provenance.json` → `bald_scripts`.
   Write `packages` with these three CPVs, one per line in the order below.
   Put the three verified archives in `distfiles/` by basename. The
   additional sources under the pinned source revision are
   `distfiles/6e/libmrss-0.19.4.tar.gz` (SHA-256
   `28022247056b04ca3f12a9e21134d42304526b2a67b7d6baf139e556af1151c6`)
   and `distfiles/6b/rsstail-2.2.tar.gz` (SHA-256
   `df4ec84b4f9c1c01ce4fa6bbe740cf02bcdefaab8af019c5705770b682c0b328`).
   Make these files readable inside the guest.
3. Under `/seed/binpkgs/net-libs/` place
   `libnxml/libnxml-0.18.6-1.gpkg.tar` and `libmrss/libmrss-0.19.4-2.gpkg.tar`.
   Retrieve both with `nxml_inputs.objects(cache, {digest1, digest2})`,
   using the SHA-256 values in `release.json` under `dependency.gpkg_sha256`
   and `consumers["net-news/rsstail-2.2"].via.gpkg_sha256`. The second
   digest is `bbbff824dd8857f9081588f975e9890143d3892bb93b746ed683ef2da11f97bc`.
4. In the guest run `bash /seed/configure.sh` and
   `PKGDIR=/seed/binpkgs emaint binhost --fix`. Run
   `bash /seed/capture.sh "$cpv"` for each row. Save `/corpus/.` as
   `$batch/recaptured/category__package-version/` immediately after each
   capture. Before each consumer, locally merge the preceding numbered
   dependency using the command below with `dep` set to the preceding CPV.
   Only the SHA-256-verified local packages were used. Package signatures
   were not validated.

```sh
PKGDIR=/seed/binpkgs FEATURES="-binpkg-request-signature -getbinpkg" \
  emerge --getbinpkg=n --usepkgonly --nodeps --oneshot "=$dep"
```

| Capture CPV | Identical GNU ld replays | Direct objects with debug DWARF | Excluded |
| --- | ---: | ---: | ---: |
| `net-libs/libnxml-0.18.6` | 4 | 15 | 11 |
| `net-libs/libmrss-0.19.4` | 5 | 12 | 11 |
| `net-news/rsstail-2.2` | 1 | 1 | 0 |

Run the [sandboxed capture checker](../../check_capture.md) on the host
with `--cpv "$cpv" --corpus "$batch/recaptured/${cpv//\//__}" --base "$base"`.
Keep stdout as `$batch/${cpv#*/}.gate.json`. Check exit 0 and `ok`. The
toolchain here was GCC 16.2.1 and GNU ld 2.47 with `-O0 -g -pipe`.
Use the [binding instructions](binding36_nxml.md) for the two consumers,
selecting the six gate records. All six stored library objects matched.
Both installed records lacked RESTRICT, so binding returned 1.

## Additional comparisons

Keep the following relative paths under `$batch/rebuilt/` for the optional
test. Use the local installation’s `/var/db/pkg/net-libs/libnxml-0.18.6/`
as `vdb/`. The checks read CONTENTS, environment.bz2, the ebuild, BUILD_ID,
BUILD_TIME, BINPKGMD5, USE, LICENSE, INHERITED, REPO_REVISIONS and
NEEDED.ELF.2. Save `sha256sum` output for the six installed regular files
using their absolute paths as `installed.sha256`. CONTENTS agreed with the
GPKG image, including both symlinks. The GPKG environment SHA-256 was
`a61147921fadd317f32b8e11c5c0fb6766c6f2ab20f592b31635fa30a956af90`.
The local VDB environment hash was
`3368b30663f3b31df6615dd872268c27fc41b525f24dbd1c0330e247455420dd`.
Both contained the same checked declarations, including empty RESTRICT.

Repeat libnxml with fresh `/corpus/{hcache,store,records/{tmp,links}}`
directories writable by the build user as in capture.sh. Set `/etc/corpus/mode`
to the linker for each row. Run `bash /seed/compile.sh net-libs/libnxml-0.18.6 "$profile"`
then `ebuild /var/db/repos/gentoo/net-libs/libnxml/libnxml-0.18.6.ebuild install`.
Retain files from `/var/tmp/portage/net-libs/libnxml-0.18.6/`, where the
source is `work/libnxml-0.18.6/src`. The linked library is under its
`.libs/` and the installed one is `image/usr/lib64/libnxml.so.0.18.6`.

| Linker | Profile | Save under `rebuilt/` |
| --- | --- | --- |
| bfd | debug | `debug-src/`, `debug-linked` and `debug-installed` |
| bfd | release | `bfd-objects/` from .libs and `bfd-installed` |
| lld | release | `lld-objects/` from .libs and `lld-installed` |

The release builds used `-O2 -pipe`. Both reproduced all 12 object hashes.
GNU ld reproduced the installed dependency bytes. LLD reproduced the
before-install and installed target bytes. The second debug build reproduced
the first link and installed bytes. Its build ID
`682c273abf1d1a8773aae2a93e6482f92ee4bc7f` and allocated sections agreed
across stripping.

Generate separate [target role hints](../../role-evidence.md) and run all
25 checks from the checkout root.

```sh
cpv=net-libs/libnxml-0.18.6
"$py" -B "$d/review_owners.py" --captures "$batch/recaptured" --cpv "$cpv" \
  --release-objects "$work/cache/objects.parquet" --out "$batch/target-draft.json"
"$py" -B "$d/role_evidence.py" --debug "$batch/target-draft.json" \
  --release "$work/cache/invocations.parquet" \
  --rules "$cpv" "$work/cache/src/gentoo/net-libs/libnxml/libnxml-0.18.6.ebuild" \
  --rules "$cpv" "$batch/rebuilt/debug-src/Makefile.am" >"$batch/target-roles.json"
W36_NXML_CACHE="$work/cache" W36_NXML_BUILD="$batch" \
  "$py" -B -m unittest discover -s "$p" -p 'test*36*nxml.py' -v
```

All four debug outputs had exact release path matches. Every decision
remained null. These builds establish local reproducibility for the tested
inputs and toolchain only. They did not run application tests, reproduce
every package archive or establish ownership of anyone else’s captures.
