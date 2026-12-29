# Audio debug retries

Run from the Bald root on amd64 Linux with Python 3.12+, curl, tar, zstd, GNU readelf and a
disposable Docker daemon (prefer rootless). Keep all inputs and results outside
Git. The download phase is anonymous. Use a private cache with one writer.

```bash
set -euo pipefail
a=scripts/gentoo-corpus/debug/retries/Audio
work=$(mktemp -d)
cache=$work/cache
python3 "$a/retry.py" "$cache" --fetch
r=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/ccdc15369331c3f30017552b19ee2e2250848f6e
# Skip these three commands if the coordinator already has this base.tar in cache.
curl -qfsSL --retry 3 "$r/data/pack-00004.tar" -o "$work/base.pack"
echo "10f973f39de98d2f0b75c40f7f8d33f9e47397b85a4cc92b59595853a8351e7b  $work/base.pack" | sha256sum -c -
tar xOf "$work/base.pack" 856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843.zst | zstd -dc --long=27 > "$cache/base.tar"

# Offline from here. Omit the CPV to run all five. Always use a fresh output.
bash "$a/run.sh" "$cache" "$work/run" media-sound/brutefir-1.0o
```

Use `python3 "$a/retry.py" "$cache" --stage "$work/plan"` for offline staging
alone. The runner rechecks the base, archive, tree, binaries and scripts.
Each CPV gets a new container with no network or host mounts. Inspect
`recaptured/category__PF/` for build.log, retry.json, status, build.ns,
effective.json, records/installed.json, records/links-bfd and store. Keep failed
attempts separate. These are raw captures for the coordinator's DWARF, replay,
notice and packing checks. No applications are launched or results uploaded.

## Provenance

The root release indexes at the revision above supply build USE, BINPKGMD5
and LDFLAGS (packages.parquet), dependency SHA-256 (runtime.parquet) and
compressed offsets and sizes (objects.parquet). inputs.json records these
joins. The public shard gentoo-debug/recovery-20261229-b/w001/part-01 supplies
filter.py, configure.sh, capture.sh and compile.sh via its pinned SHA256SUMS.
Its provenance.json pins Bald f15fd196e30a6a5f5f352730675f6e95a00b7712,
the base and Gentoo 57dec8dc002a965c647f8d7acd4ffb459e7a31fc. We stage the
profile, eclasses, licenses, layout and selected package files. The sources
dataset d816a027f196fc4fa25e17e3fa50815deac0e394 supplies the exact distfiles
and package hashes. Its expanded Manifests include local files. The tree
Manifests used by Portage contain identical DIST lines only. Both hashes
are recorded. No changes to upstream archives, ebuilds or Gentoo patches.

## Dependency selection

The four successful releases used `-O2 -pipe`. The shard requests
`-O0 -g -pipe` for both C and C++, inheriting base LDFLAGS. GOM's release
flags are empty. We add a local
binary-only Portage step before capture. It indexes the staged files and installs exact CPVs, skipping
dependency solving and profile USE filtering because these are the verified
build variants. This restores the libraries needed for compilation.

* Snipes and LPairs need SDL 1.2 with sound and video. Preserve LPairs'
  default sound and the base gettext 0.23.2. Snipes also links eight PBM
  resources using ld -r. Those objects have no compiler DWARF.
* Mures needs joystick, SDL_image, SDL_net and SDL_ttf with FreeType and
  libpng. Keep OpenGL off. All three games use libsdl-1.2.68, a wrapper
  loading libsdl2-2.32.10. The latter is absent from their runtime rows.
  Take the object from app-emulation/faudio-26.11 with identical build USE
  and BINPKGMD5 to all three games.
* BruteFIR links both FFTW precisions (-lfftw3 and -lfftw3f). Use slot 3.0
  fftw-3.3.10-r1 with OpenMP, ALSA and the jack2 provider. The base supplies
  flex 2.6.4-r6. Skip the virtual/jack marker and jack-example-tools.
* GOM has a failed release build and no runtime row. Its ebuild uses
  ncurses and virtual/pkgconfig. The base has ncurses-6.5_p20251220 with
  tinfo, pkgconf-3.0.7, autoconf-2.73-r2 and automake-1.19.

## Differences from the public debug baseline

The staged compile.sh sets both flag variables for the exact target. All
options below follow `-O0 -g -pipe`. Snipes and BruteFIR need no additional
flags. The retry never changes USE or LDFLAGS.

* LPairs main.c:167 lacks the declarations for setlocale and LC_ALL. Add
  `-include locale.h` during configure and compilation. This changes the
  configure probe for setlocale from yes to no because of its test prototype.
  The real program links with sound enabled.
* Mures go_gl.c is guarded by HAVE_GL. Its baseline object lacked
  .debug_info. Use the shard's `-g3 -fno-eliminate-unused-debug-symbols
  -fno-eliminate-unused-debug-types` for Mures and for GOM, whose
  gom_iface_x.c is guarded by GOM_ENABLE_X_GOMII.
* GOM also needs `-std=gnu17`. With GCC 16's C23 default, the empty argument
  list of gom_file_optarg_get specifies zero parameters. The callback at
  gom_file.c:219 expects a char pointer argument. GNU17 restores the earlier
  declaration rules. This retry tests compilation only.

The runner checks the effective flags and USE, installed dependency MD5s,
successful target output hashes and .debug_info sections of relative direct
.o inputs after verifying their SHA-256. It reports the Snipes PBM objects
separately. The coordinator must explicitly handle these data-only inputs
before admitting Snipes under an all-objects DWARF requirement.

## Check the joined evidence

With PyArrow installed, reuse the cache and shell variables above.
The Source helper is extracted into scratch from the fetched branch without
merging it.

```bash
git fetch origin refs/heads/codex/ready/corpus/Gentoo29Source
git show c177c31531f186333ab6e3cf74210fbf1e4e1ebb:scripts/gentoo-corpus/debug/sources.py > "$work/sources.py"
for name in packages runtime objects; do
    curl -qfsSL "$r/$name.parquet" -o "$work/$name.parquet"
done
python3 "$work/sources.py" --cache "$work/src-cache" --out "$work/src" \
    games-action/snipes-1.0.4-r1 games-puzzle/lpairs-1.0.5 games-puzzle/mures-0.5-r2 \
    media-sound/brutefir-1.0o media-sound/gom-0.29.103-r1
python3 "$a/retry.py" "$cache" --stage "$work/all"
python3 -B "$a/test_audio.py" "$work" "$work/src" "$work/all"
```
