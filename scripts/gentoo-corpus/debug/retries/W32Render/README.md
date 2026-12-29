# W32 Render debug retries

These Linux amd64 smoke builds exercise the five Gentoo source recipes with
a pinned Debian GCC 12 toolchain. They stop at linking and DWARF inspection.
No installation of the targets, application invocation, tests from upstream,
manual generation, Portage capture, replay or publication is part of this run.

## Reproduce from the repository root

Use a fresh, trusted scratch directory outside Git. These commands need
Python 3.11+ with PyArrow, GNU tar, awk, curl and a local Docker daemon.
Only the first block needs network. The Docker config directory starts empty.

```bash
set -euo pipefail
r=scripts/gentoo-corpus/debug/retries/W32Render
w=$(mktemp -d)
echo "$w"
rev=74401795299e7be1654b8dd0f72a8b41ab0f639e
url=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve
curl -qfsSL "$url/$rev/packages.parquet" -o "$w/packages.parquet"
mapfile -t targets < <(awk '{sub("/recipe.json$","",$2); print $2}' "$r/recipes.sha256")
python3 "$r/../../sources.py" --cache "$w/cache" --out "$w/stage" "${targets[@]}"
bash "$r/tools.sh" "$w" fetch
```

```bash
python3 -B "$r/test_render.py"
python3 "$r/render.py" "$w"
bash "$r/tools.sh" "$w" install
bash "$r/run.sh" "$w"
# Single retry, replacing its log
bash "$r/run.sh" "$w" media-gfx/maim-5.8.1
docker image rm "$(cat "$w/image")"
```

The source worker pins kheavey/gentoo-linker-corpus-sources at
`d816a027f196fc4fa25e17e3fa50815deac0e394`. Each recipe digest covers its
archive SHA-256 and the ebuild, Manifest and patch hashes. render.py matches
the release USE row at tree `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`
to one configuration and its exact distfile path. It verifies every file
and writes the root packages.parquet row including installed dependency
versions, USE and binary package metadata to stage/CPV/release.json.
All five release rows succeeded with -O2 -pipe. Keep the scratch tree private
and unchanged between staging and building.

The tools image uses an immutable bookworm base and the SHA-256 list of
344 Debian files in deps.lock, including the older giblib pair from the
Debian pool. Installation and each build use separate network-disabled
containers with streamed inputs and no host mounts. Build containers run
as uid 65534 without capabilities. Logs under "$w" show the archive actually
unpacked, compilation and linked-output hashes. Check the run exit code.
The awk check requires nonempty DWARF producers with final -O0 and -g in
each listed ELF. It cannot detect a translation unit missing DWARF entirely.

## Gentoo settings to preserve

| Exact CPV | Release dependencies and retry details |
| --- | --- |
| media-gfx/enblend-4.2.0_p20240424-r1 | vigra-1.12.2[openexr], openexr-3.3.3, tiff-4.7.1, lcms-2.19.1, gsl-2.7.1-r3, boost-1.91.0-r3, JPEG and PNG. Apply the five ebuild patches in order. Remove the forced Release cache assignment, select Debug, SSE2 and OpenMP, disable docs and allocator options. Build only enblend and enfuse serially to avoid help2man. |
| media-gfx/gozer-0.7-r5 | giblib-1.2.4-r2, imlib2-1.12.6 and libXext-1.3.7. Apply both patches, rename configure.in and regenerate. The build-system patch drops hard-coded -O3. |
| media-gfx/maim-5.8.1 | slop-7.7-r1, glm-1.0.3, X11, Xcomposite, Xext, Xfixes, Xrandr, Xrender, PNG, JPEG and WebP. Debug with MAIM_UNICODE off. |
| media-gfx/sxiv-26 | imlib2-1.12.6 with JPEG and PNG, libX11-1.8.14 and libXft-2.3.9. Patch Makefile and turn off GIF and EXIF. |
| sci-astronomy/xfitsview-2.2-r2 | motif-2.5.2-r3. Apply build-system patch, remove old C files, export AR and pass singular CFLAG for src/Makefile.in alongside CFLAGS. |

For a separate Gentoo run use the same target USE and package_use from
release.json and the pinned GCC 16 root. The pilot
`gentoo-debug/recovery-20261230/w001/part-01` at the revision above covers
different CPVs. Its build/capture.sh saves compile-phase A to archives
and effective.json. After adapting the pilot to a claimed CPV and preparing
its dependency layer, validate both files with
`python3 "$r/render.py" "$w" --pilot "$cpv" "$capture_directory"`.
This checks USE, A and C/C++ settings. Also verify actual linked producers
and object coverage before accepting captures. Smoke A is the verified tar
input, independent of Portage's compile hook.
