# Desktop debug retries

Use Bash, Python 3.12+, curl, zstd and a disposable amd64 Linux Docker
daemon. Start at the repository root. Use a private scratch directory outside
Git and allow space for the 2.28 GB base plus four containers in parallel.
Run one exact CPV at a time on smaller hosts, with a fresh output each time.

```bash
set -euo pipefail
d=scripts/gentoo-corpus/debug/retries/W32Desktop
w=$(mktemp -d)
python3 -B "$d/test_w32desktop.py"
python3 -B "$d/retry.py" "$w/cache" --fetch
# Offline from here
bash "$d/run.sh" "$w/cache" "$w/all"
python3 -B "$d/check.py" "$w/all/recaptured/"*
# Example separate retry
bash "$d/run.sh" "$w/cache" "$w/one" games-arcade/gnujump-1.0.8-r2
```

The fetch step uses public HTTPS and verifies the cache. To inspect the plan
without Docker run `python3 -B "$d/retry.py" "$w/cache" --stage "$w/plan"`.
The runner stages again, imports the filtered base and uses docker cp with
fresh network-disabled containers. It runs Portage through compile only.
Keep build.log and the raw capture under recaptured for each attempt, even
on failure. No application tests, replay, packing or publication.

## Inputs

* kheavey/gentoo-linker-corpus at 74401795299e7be1654b8dd0f72a8b41ab0f639e,
  pilot gentoo-debug/recovery-20261230/w001/part-01. The pinned SHA256SUMS
  authenticates the pilot helpers and provenance including the base, Gentoo
  tree 57dec8dc002a965c647f8d7acd4ffb459e7a31fc and Bald capture tools.
  The driver reuses the sibling Audio staging functions with Desktop pins.
* Target files and archive records come from debug/sources.py using
  kheavey/gentoo-linker-corpus-sources at d816a027f196fc4fa25e17e3fa50815deac0e394.
  The tree Manifest hash replaces the expanded source index Manifest hash
  for Portage. Each target uses the unmodified ebuild and its own patches.
* inputs.json matches the release packages.parquet dependency CPV, USE
  and BINPKGMD5 against runtime.parquet dependency objects across packages.
  objects.parquet supplies the pack, offset and compressed length. Check
  SHA-256 on decompression and MD5 again against the installed VDB.
  Micropolis overrides three GNUjump SDL pins before copying into Docker.
  These are compile inputs only. Binary-only emerge uses --nodeps.
* The base lacks X protocol headers. Use X.Org xorgproto-2025.1.tar.xz
  (x11-base/xorg-proto-2025.1), verified against the pinned tree Manifest
  SHA-512 and locked by SHA-256. Install its headers and pkg-config files
  inside the disposable guest outside Portage. The base provides flex,
  bison and autoconf-archive-2024.10.16-r2.

## Results

Use the pilot's GCC 16.2.1_p20260926, GNU ld.bfd 2.47 and amd64 23.0
profile. Replace release -O2 with -O0 -g -pipe for C and C++. Retain
the base linker flags including -Wl,-O1. The checker compares the exact
compile-phase A and effective USE, the installed binaries, and the final
executable digest against a successful BFD link. It checks the last
optimization and debug options on every target DW_AT_producer line in that ELF.

* xvile uses Xaw, Xt, Xpm and ncurses with Perl and verify-sig off.
  The compile target needs no installed vile application.
* ratpoison keeps history, xft and xrandr enabled, with Emacs and sloppy
  disabled. The base supplies readline.
* GNUjump failed with both release linkers. In the first debug attempt
  GCC 16 diagnosed conflicting declarations of updateInput and freeGame.
  Use -std=gnu17 for the old empty parameter lists. Restore the release
  OpenGL, PNG and Vorbis variants and keep the musl patch and autoreconf.
* Micropolis keeps the ebuild's -j1 and -fno-strict-aliasing. The first
  -O0 attempt failed to link the bundled Tcl interpreter because the
  unused static bringInMathErr pointer in tclxcret.c references matherr.
  Use -ftoplevel-reorder to drop unused file-scope statics at -O0.

| Exact CPV | Compile-phase A | ELF | Target producers at -O0 -g |
| --- | --- | --- | ---: |
| app-editors/xvile-9.8z-r1 | vile-9.8z.tgz | xvile | 60 |
| games-arcade/gnujump-1.0.8-r2 | gnujump-1.0.8.tar.gz | gnujump | 20 |
| games-simulation/micropolis-1.0_p20250710 | micropolis-c24fb94b88efa4689338543a8f7bb046fe5a1aaf.tar.bz2 | sim | 141 |
| x11-wm/ratpoison-1.4.9-r3 | ratpoison-1.4.9.tar.xz | ratpoison | 23 |

The first GNUjump link passed compilation with GNU17 but failed the initial
all-producer check. Its call to atexit pulls one prebuilt -O2 unit from
glibc-2.43-r7. Require exactly one such unit, matching atexit.c, the glibc
build directory, producer hash and libc_nonshared.a input hash. Keep this
exception visible for downstream review. The counts cover the named ELFs,
excluding auxiliary links such as configure probes and xvile filters.
