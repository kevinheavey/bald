# GameDeps debug retries

Use Bash 5 on amd64 Linux, Python 3.12 with PyArrow (tested with 27.0.0),
curl, GNU tar, zstd, readelf, a full Bald checkout and a disposable Docker
daemon. Start at the repository root. Use private scratch outside Git with one
writer and space for the base, image, containers and captures.

```bash
set -euo pipefail
g=scripts/gentoo-corpus/debug/retries/GameDeps
w=$(mktemp -d)
python3 -B "$g/stage.py" "$w" --fetch
# Offline from here. This separate stage is only for the plan tests.
python3 -B "$g/stage.py" "$w" --stage "$w/plan"
python3 -B "$g/test_gamedeps.py" "$w" "$w/plan"
JOBS=3 bash "$g/run.sh" "$w" "$w/run"
```

The runner creates its own fresh stage. The default is one container at a
time. To select a subset, append exact CPVs from `packages` after the output
directory, or before `--fetch` for a smaller cache. Discard incomplete stages.
A cache mismatch fails closed. Replace corrupt inputs before refetching.

## Pins and scope

The pilot is `gentoo-debug/recovery-20261230/w001/part-01` in
`kheavey/gentoo-linker-corpus@74401795299e7be1654b8dd0f72a8b41ab0f639e`.
Its checked provenance pins the base, Gentoo tree, capture and configure
helpers and two scripts read with git show. The sibling debug sources.py
verifies the ebuild, patch files, metadata and exact USE archives against
`kheavey/gentoo-linker-corpus-sources@d816a027f196fc4fa25e17e3fa50815deac0e394`.
Only DIST entries go into thin Manifests. No host package phases run.

Each line of `providers` is CPV, BINPKGMD5 and unpacked gpkg SHA-256.
Join the target's packages.parquet dependency metadata to runtime.parquet
by exact CPV, USE and pinned SHA-256, then objects.parquet by SHA-256 for
the zstd range. Check both hashes before copying. This also works for games
without runtime rows. Nine use libsdl 1.2.68 plus libsdl2 2.32.10.
Bomberclone uses SDL_mixer without Vorbis. Amoebax and Toppler use the
Vorbis build. Generator takes libjpeg-turbo. Bomberclone's SDL_image configure probe
also links -ljpeg unconditionally. Its own installed list lacks JPEG, so
retry.json identifies Generator as the donor of the exact 3.1.4.1 gpkg. Dopewars takes GLib.
Base tools and libraries including ncurses come from the pinned image.
This is a compile subset. The guest installs explicitly selected binary
packages with --nodeps. No game installation, test suite or gameplay is needed.

XBomber and XBubble also need protocol headers. The runtime index has no
xorg-proto gpkg. Use only include/X11 from the public xorgproto-2025.1
tarball, checked against the pinned Gentoo Manifest. This supplies headers
without installing the protocol package or claiming its binary identity.

Each container has network none, no host binds and no forwarded host
environment. Use the pilot's amd64 23.0 profile, GCC 16, GNU ld.bfd 2.47
and -O0 -g -pipe. Retain -j4 except for Generator. Its parallel gen68k jobs
truncated cpu68k-1.c, so run make serially there. Gngb's configure script
adds -O3 after CFLAGS. Use the pilot's MAKEFLAGS technique at compile time,
preserving SDL defines and the ebuild's GNU89 dialect. The first Gngb build
linked but failed the producer gate. With -O3 removed, GNU89 extern inline
left get_word, get_byte, push_r, pop_r and update_gb_pad unresolved. Only
Gngb gets a Portage user patch. It enables the ebuild's existing non-inlining
branch of src/global.h for unoptimized builds. The indexed ebuild and
distfile stay unchanged.

The staged compile helper adds GNU17 for the pre-C23 callbacks in Moon-buggy,
XBubble and GNUBoy, and for Wakkabox's bool typedef. Generator uses GNU17
and keeps zlib pointer-type diagnostics as warnings. Amoebax needs GNU++17
for its std::accumulate callback taking a non-const lvalue reference.
Toppler has a QNX-only translation unit, qnxicon.c. Dopewars has winmain.c.
Gngb's video_gl.c is empty with OpenGL disabled. Use the pilot's -g3 and
unused debug symbol and type retention flags for all three targets.
XBomber needs GNU89 for implicit declarations and
-Wno-error=incompatible-pointer-types for its callback table. These settings
are for compilation only. The retries do not establish runtime correctness.

Keep retry.json from the seed alongside the matching recaptured directory. Verify again with

```bash
s=games-action__deathchase3d-0.9-r1
python3 -B "$g/verify.py" "$w/run/$s/retry.json" "$w/run/recaptured/$s" --json
```

The gate checks compile status, installed providers, USE, flags, both A lists,
named successful BFD game links and the hashes and DWARF producers of direct
game objects. Static library members and auxiliary tools need separate review.
Keep all logs, stores and JSON evidence outside Git. Replay, ownership and
license review are separate coordinator steps before admission.
