# Guile offline retries

From the Bald root on Linux amd64, use Python 3.12, curl, GNU tar, zstd,
readelf and a local Docker daemon. Keep the cache private and outside Git.
The fetch step only downloads public inputs. Use a new output path for each
run. Omit the CPV arguments to build all five.

```bash
set -euo pipefail
m=scripts/gentoo-corpus/debug/retries/GuileDeps
w=$(mktemp -d)
echo "$w"
r=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
s=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394
python3 -B "$m/retry.py" "$w/cache" --fetch
curl -qfsSL "$r/data/pack-00004.tar" -o "$w/pack.tar"
echo "10f973f39de98d2f0b75c40f7f8d33f9e47397b85a4cc92b59595853a8351e7b  $w/pack.tar" | sha256sum -c -
tar -xOf "$w/pack.tar" 856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843.zst | zstd -dc --long=27 > "$w/cache/base.tar"
bash "$m/run.sh" "$w/cache" "$w/all"
bash "$m/run.sh" "$w/cache" "$w/one" dev-scheme/guile-gnutls-4.0.1
```

For staging alone use `python3 -B "$m/retry.py" "$w/cache" --stage "$w/plan"`.
Staging rechecks cached files, the base tar and local Bald helpers against
the pinned pilot `gentoo-debug/recovery-20261230/w001/part-01`. It selects
profiles, eclasses, licenses and package directories from Gentoo
57dec8dc002a965c647f8d7acd4ffb459e7a31fc. The pilot filter, configuration,
compile and capture scripts are unchanged. Each target gets its own
networkless container with copied inputs, no bind mounts and an empty
Docker client config. Only the guest installs dependencies and runs
`ebuild clean compile`. No target tests or install phase.

## Audit the plan

With PyArrow installed, check the exact archive and ebuild joins, release
dependency BINPKGMD5s, runtime CPV and USE matches and object pack ranges.
The source-only inputs use the pinned tree. The eselect-guile-20250224
ebuild uses its bundled module. Git also needs bytestructures-2.0.2-r100,
absent from the source snapshot. The upstream v2.0.2 tarball matches the
tree Manifest SHA512 and is pinned by SHA256 in retry.py. These two local
source merges do not claim byte identity with release binary packages.

```bash
for f in configurations sources; do
    curl -qfsSL "$s/$f.parquet" -o "$w/$f.parquet"
done
for f in packages runtime objects; do
    curl -qfsSL "$r/$f.parquet" -o "$w/rel-$f.parquet"
done
GUILE_INDEXES="$w" python3 -B "$m/test_guiledeps.py"
```

## Interpret results

Keep the complete work directory out of Git. Inspect each
`recaptured/dev-scheme__*/build.log`. Rerun verification with
`python3 -B "$m/evidence.py" "$cpv" "$w/all/recaptured/${cpv//\//__}"`.
A successful compile with only probes contributes no candidate. For a
candidate the checker validates effective flags, USE, both A lists, installed
dependencies, stored input hashes and direct ELF object DWARF producers.
GNU replay, packaging, license and notice review remain separate steps.

The shared additions are Guile 3.0.11-r1, boehm-gc 8.2.12 and
libatomic_ops 7.10.0. Installing eselect-guile first allows the Guile
post-install hook to select the interpreter. Reloading /etc/profile.env
brings /usr/share/guile-data/3.0/pkgconfig into the guest shell. Git adds
libgit2, libssh2 and llhttp. The lzlib binding adds lzlib. GnuTLS, ncurses,
libunistring and the build tools come from the verified base. See
inputs.json for exact CPVs and digests.

### Ncurses compatibility experiment

The unmodified guile-ncurses-3.1-r100 fails at menu_type.c lines 321–324.
The pinned ncurses headers make ITEM opaque. menu_spec.c also accesses
MENU directly. For a separate compile-only experiment run

```bash
bash "$m/run.sh" "$w/cache" "$w/menu" --menu-patch
```

This selects only guile-ncurses and uses the ebuild's user patch hook.
The two translation units include the pinned wide curses header first and
clear NCURSES_OPAQUE_MENU so menu.h exposes its own structure declarations.
Keep this result separate from unmodified captures. Private structure layout
compatibility is unverified. Do not use the resulting library at runtime.
