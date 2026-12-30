# Graphics retries

Use an empty trusted scratch directory on amd64, Python 3.12 with PyArrow
(tested with 27.0.0), curl, zstd, GNU tar and isolated Docker. Prefer rootless
Docker. No host mounts, credentials or package execution on the host.
The commands assume Bash in the Bald checkout. Keep all outputs local.

```bash
set -euo pipefail
g=$PWD/scripts/gentoo-corpus/debug/retries/Graphics
w=$(mktemp -d)
git fetch --no-tags origin refs/heads/codex/ready/corpus/Gentoo29Source
git show c177c31531f186333ab6e3cf74210fbf1e4e1ebb:scripts/gentoo-corpus/debug/sources.py > "$w/sources.py"
cd "$w"
D=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve
R=$D/ccdc15369331c3f30017552b19ee2e2250848f6e
P=$R/gentoo-debug/recovery-20261229-b/w001/part-01
B=https://raw.githubusercontent.com/kevinheavey/bald/f15fd196e30a6a5f5f352730675f6e95a00b7712/scripts/gentoo-corpus
mkdir build
curl -qfsSL "$R/packages.parquet" -O
for f in capture.sh configure.sh compile.sh filter.py; do
    curl -qfsSL "$P/build/$f" -o "build/$f"
done
for f in collect.py ld-capture.py; do curl -qfsSL "$B/$f" -o "build/$f"; done
cpvs=(media-gfx/{jp2a-1.3.2,pdf2svg-0.2.3-r2,viewer-0.8.0-r2} media-libs/{allegro-4.4.3.1-r1,urt-3.2_rc1_p20250101})
python3 sources.py --cache cache --out stage "${cpvs[@]}"
curl -qfsSL https://codeload.github.com/gentoo/gentoo/tar.gz/57dec8dc002a965c647f8d7acd4ffb459e7a31fc -o tree.tgz
curl -qfsSL "$D/40f33a94d8b040ddd770db6f50aab95fea256127/data/pack-00004.tar" -o runtime.tar
echo '10f973f39de98d2f0b75c40f7f8d33f9e47397b85a4cc92b59595853a8351e7b  runtime.tar' | sha256sum -c -
tar -xOf runtime.tar 856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843.zst | zstd -dc --long=27 >base.tar
bash "$g/image.sh"
for cpv in "${cpvs[@]}"; do
    python3 "$g/graphics.py" . "$cpv" "jobs/$cpv"
    python3 "$g/dependencies.py" tree "jobs/$cpv" distfiles --fetch
done
python3 -B "$g/test_graphics.py" . distfiles
```

For a coordinator-assigned CPV run one fresh container. Keep the log on failure. Generate a fresh job directory for each attempt.
Reuse the verified image and cache for other assigned jobs. Omit `--fetch`
for cache-only staging. Remove only the two scratch images after the last job.

```bash
cpv=media-gfx/jp2a-1.3.2
bash "$g/retry.sh" "$(cat image.id)" "jobs/$cpv" >"jobs/$cpv/build.log" 2>&1
# After all jobs
docker image rm "$(cat image.id)" "$(cat base.id)"
```

## Evidence and changes

The Source worker pins kheavey/gentoo-linker-corpus-sources at
`d816a027f196fc4fa25e17e3fa50815deac0e394`. The hashes in `targets.json` bind the exact
ebuilds, patches and source archives. The full release Manifests include
AUX, EBUILD and MISC records. Their DIST entries agree with the Git tree.
Dependency downloads use the filename buckets on distfiles.gentoo.org
and the pinned tree's size, BLAKE2B and SHA512.

`plan.json` retains the entire release row and staged source evidence.
The common installed CPVs across the five rows were present in the release
base VDB. The remaining inventories exclude the target and supply version
masks and USE settings. The inventories include transitive and build dependencies. Portage resolves the ebuild graph offline.
The public shard's capture scripts retain GNU ld, the release profile,
`ebuild clean compile` and requested C/C++ flags `-O0 -g -pipe`.
Each target gets a separate container and source-built dependencies use
base flags. Dependencies can differ in build time and binary identity.

| Target | Release evidence and retry |
| --- | --- |
| jp2a | Five additional packages include NASM, libexif, libjpeg-turbo, libpng and libwebp with jpeg and png. Base ncurses has tinfo. Keep curl off. Baseline curl.o lacked DWARF. Add the shard’s -g3 and both -fno-eliminate-unused-debug-* flags for this target only. |
| pdf2svg | 31 additional packages. Keep Poppler 26.09.0 with cairo, Cairo 1.18.4-r1 with glib, pixman, fonts, HarfBuzz and image codecs. The SVG requirement uses the ebuild's svg(+) default. |
| viewer | 23 additional packages. Keep ~amd64 and libglvnd 1.7.0 with X, GLU, freeglut, Xmu, Xt, ICE, SM and their X dependencies. |
| allegro | Base CMake and Ninja. Keep X, audio drivers, JPEG, PNG, OpenGL and Vorbis off. |
| urt | Library configuration without tools, GIF, PostScript, TIFF, static libraries or X. The ebuild adds PIC and disables strict aliasing. |

Three retries change the build beyond flags and dependency installation.
The changes are recorded in `plan.json` under `adjustments`.

- pdf2svg excludes the extra Python 3.15 slot selected by global ~amd64.
  The release uses the base Python 3.14.10_p1 and Python 3.14 bindings.
- Allegro fails at CMakeLists.txt line 967 with CMake 4.3.6 because
  get_target_property queries disabled allegrogl, jpgalleg, loadpng and logg
  targets. The explicit Gentoo user patch skips their pkg-config metadata.
  Keep the patch with the recipe and corresponding sources. The patched
  build captured liballeg.so.4.4.3. All 123 direct package objects had
  DWARF producers reporting -O0 and -g.
- URT still enters cnv and get with tools disabled. The unmodified command
  failed on tiffio.h and X11/X.h. Pass `MAKEOPTS="-j4 OPTDIRS="` to limit
  the top-level build to lib. This omits all tool links, including converters.
  The offline retry produced librle.so.3.1.0 with one raw GNU ld capture.
  All 26 direct objects had DWARF producers reporting -O0 and -g.

The jp2a retry retained DWARF for all seven objects, including curl.o.
The viewer build passes an extra -O2 on the final driver link line from
upstream. All six input objects compiled at -O0 -g, confirmed in DWARF.
The first three release builds used `-O2 -pipe`. Both release linker
attempts failed for Allegro and URT and their flag fields are empty.
`raw/` follows the shard's recaptured layout. `differences.json` compares
effective settings and the installed inventory, including changed package
identities. A raw link count includes probes. Check actual object producers,
DWARF, replay, ownership, notices and publication eligibility separately
before marking any capture complete.
