# X11 debug retries

Use the CPVs in `packages` individually after coordinating claims. The six
lines are a scope list, not a queue or a statement of successful captures.

## Resolve and verify

From the repository root with Python 3.12 and PyArrow (tested with 27.0.0),
use a fresh scratch directory. This reads the release **root** packages table.
The example debug shard has different targets.

```bash
set -euo pipefail
x=scripts/gentoo-corpus/debug/retries/X11
w=$(mktemp -d)
rev=ccdc15369331c3f30017552b19ee2e2250848f6e
src=c177c31531f186333ab6e3cf74210fbf1e4e1ebb
git fetch --no-tags origin refs/heads/codex/ready/corpus/Gentoo29Source
git show "$src:scripts/gentoo-corpus/debug/sources.py" > "$w/sources.py"
curl -qfsSL "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/$rev/packages.parquet" -o "$w/packages.parquet"
mapfile -t targets < "$x/packages"
python3 "$w/sources.py" --cache "$w/cache" --out "$w/staged" "${targets[@]}"
python3 -B "$x/test_x11.py" "$w/staged" "$w/packages.parquet"
python3 "$x/retry.py" "$w/staged" "$w/packages.parquet" "$w/bundles"
```

The worker verifies kheavey/gentoo-linker-corpus-sources at
`d816a027f196fc4fa25e17e3fa50815deac0e394`. Add `--offline` for a warm cache.
`recipes.sha256` pins its exact recipe JSON serialization. Each plan carries
the ebuild, Manifest, patch and archive hashes, release flags and outcomes,
and selected installed dependency records including USE and BINPKGMD5.
Use the same tree `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`. Discard
partial output after an error. The providers are a check on a prepared
root, not a transitive installation order.

## Differences from release

All targets request `-O0 -g -pipe` for C and C++, inheriting base LDFLAGS.
Five release builds succeeded with `-O2 -pipe`. Hexedit failed with LLD and
BFD and has empty release flags. Its cause is unconfirmed.

| Package | Retry with release providers and options |
| --- | --- |
| curses-hexedit | ncurses 6.5_p20251220 and pkgconf. Keep r1's fno-common and pkg-config patches. Explicitly add the same tree's Manifest-listed ncurses-opaque patch through Portage user patches for public WINDOW accessors. Keep r1 and the archive unchanged. |
| pspresent | libX11 1.8.14, xorg-proto 2025.1 and Ghostscript 10.08.1. Use the ebuild Makefile patch with Xinerama off. |
| grabc | Same Xlib and protocol headers. Use the ebuild Makefile patch and export PKG_CONFIG. |
| gxmessage | GTK+ 3.24.52, GLib 2.88.4-r1, Pango 1.58.2, intltool and gettext. Apply release package.use for FreeType, libglvnd and Cairo during dependency preparation. |
| astime | Xlib, protocol headers, ICE, SM, Xext and Xpm. Keep JPEG off and all three ebuild patches including string.h. Regenerate configure under autoconf/. Add C-only `-g3 -fgnu89-inline` via package.env. configure.in removes literal `-g` and the unmodified debug link failed on inline convert2x/convert2y. Verify `-g3 -O0` in producers. |
| wmcalc | Xlib, protocol headers, Xext and Xpm via pkg-config. Stock configure. |

## Offline coordinator capture

Follow `gentoo-debug/recovery-20261229-b/w001/part-01` at the dataset
revision above. Use its verified base, tree, build helpers and configured
GNU ld shim. Supply a fresh rootless Docker image with /seed prepared as
in build/run.sh, plus the assigned package's release dependency layer.
Use the bundle's package.use before preparing that layer. The plain base
lacks X11 providers. Set IMAGE to the local image ID and cpv to the claim.

```bash
: "${IMAGE:?prepared local image}" "${cpv:?claimed exact CPV}"
grep -Fxq "$cpv" "$x/packages"
(
  id=$(docker create --network none --hostname corpus --pids-limit 512 \
       "$IMAGE" /bin/bash -lc 'sleep 28800')
  trap 'docker rm -f "$id" >/dev/null' EXIT
  docker start "$id"
  docker cp "$w/bundles/$cpv" "$id:/x11"
  docker cp "$x/capture.sh" "$id:/x11/capture.sh"
  docker exec "$id" /bin/bash -lc 'bash /x11/capture.sh "$1"' bash "$cpv"
  dest="$w/recaptured/${cpv//\//__}"
  mkdir -p "$dest"
  docker cp "$id:/corpus/." "$dest/"
)
```

Retain x11-plan.json and the extra patch with the recipe evidence. Compare
effective.json, installed records and producer flags before packing. Require
normal exclusions, notices and byte-identical replay before marking complete.
No coordinator capture, replay or publication is implied by the smoke test.

## Offline compile smoke test

`bash "$x/run-smoke.sh" "$w/bundles" x11:tools` streams each bundle to a new
unprivileged network-disabled container with no mounts. Use a local Debian
bookworm image prepared separately with build-essential, pkg-config,
libxpm-dev, libxext-dev, libsm-dev, libncurses-dev, libgtk-3-dev, intltool,
gettext, autoconf, automake and libtool. The test approximates ebuild phases
using GCC 12, Debian multiarch paths and autoreconf. It skips installation,
Ghostscript runtime, Portage and application execution. It checks DWARF
producer flags in linked binaries. Gentoo GCC 16 and opaque ncurses behavior
still require coordinator verification.

All six linked in offline Debian bookworm smoke builds with GCC 12.2,
ncurses 6.4, libX11 1.8.4, libXpm 3.5.12 and GTK 3.24.38. The first
astime attempt lost debug flags and failed at link time. With the override
all four astime compilation units reported `-g3 -O0 -fgnu89-inline`.
