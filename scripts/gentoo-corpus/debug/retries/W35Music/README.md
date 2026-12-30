# W35Music offline debug retries

All five targets compiled with Portage on Linux amd64. The 21 final ELF
links replayed byte for byte with GNU ld.bfd. Keep the cache, logs, raw
captures and reports private and outside Git.

## Local run

Use a disposable Linux x86-64 Docker daemon on `/var/run/docker.sock`.
The driver requires a local socket, the default chroot capability and
enough space for Docker's image and one guest at a time. Allow 15 GiB free
including scratch, especially with the vfs storage driver. Tested with
Docker 28.4.0, Python 3.12.14, curl 8.14.1 and zstd 1.5.7. Use an existing
Python environment with PyArrow 27.0.0, pyelftools 0.33 and zstandard 0.26.0.
The last two are for the independent producer test.

Run from the repository root with a fresh private scratch directory.
Only `--fetch` uses public HTTPS. It needs no tokens or Docker login.

```bash
set -euo pipefail
umask 077
d=scripts/gentoo-corpus/debug/retries/W35Music
w=$(mktemp -d)
echo "$w"
python3 -B "$d/stage.py" "$w/cache" --fetch

# Offline from here
python3 -B "$d/run.py" "$w/cache" "$w/run"
W35MUSIC_RUN="$w/run" W35MUSIC_CACHE="$w/cache" python3 -B "$d/test_w35music.py"
```

Each output directory must be new. The cache is reusable. To fetch or
run a subset, put exact CPVs before any options. These optional commands
inspect a plan without Docker, run one target and repeat verification of
existing captures in fresh guests.

```bash
python3 -B "$d/stage.py" "$w/cache" --stage "$w/plan"
python3 -B "$d/run.py" "$w/cache" "$w/one" media-sound/seq24-0.9.3-r1
python3 -B "$d/run.py" "$w/cache" "$w/again" --replay-from "$w/run/recaptured"
```

Use only your own captures. For each CPV the runner writes a plan under
`seeds/media-sound__…/plan.json`, a build log and a raw directory under
`recaptured/`. Successful verification adds `media-sound__….json` with the
effective settings, exclusions, input and output hashes, direct objects
and DWARF producers. The process exits nonzero on any failed CPV.
Without `W35MUSIC_RUN` the test file runs just the offline unit tests.
Setting it enables independent DWARF checks on the five captures.
With both variables the tests also replay a disposable copy of Grip
with its build ID option changed and require a byte comparison failure.

## Inputs and isolation

* `kheavey/gentoo-linker-corpus` at
  `74401795299e7be1654b8dd0f72a8b41ab0f639e`, pilot
  `gentoo-debug/recovery-20261230/w001/part-01`. Use `retry_plan.py`'s
  pinned indexes and verify the pilot SHA256SUMS, provenance, scripts,
  base and Gentoo tree `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`.
  Fetch individual packed objects with range requests and verify their
  decompressed sizes and SHA-256.
* `sources.py` uses `kheavey/gentoo-linker-corpus-sources` at
  `d816a027f196fc4fa25e17e3fa50815deac0e394`. Match CPV and enabled
  USE, verify the distfiles, ebuild and auxiliary files, and compare
  the tree's thin Manifest to the source Manifest's DIST lines. Require
  the exact compile-phase `A` for all five targets and both source-built
  dependencies. No local changes to ebuilds or application sources.
* Select a compile subset of the release installed snapshot. Check each
  runtime donor against the receiving CPV and USE. Of the 78 distinct
  GPKGs, 72 are corpus dependency objects. The remaining six come from
  SHA-256-pinned Gentoo x86-64 binhost paths in `stage.py`. They are
  xorg-proto, glib-utils,
  shared-mime-info, gtk-update-icon-cache, intltool and Perl XML-Parser.
  Public files can disappear. Preserve the verified cache for reuse.
  Never replace a missing GPKG with another build of the same version.
* Use binary-only `emerge --nodeps` with one variant per CPV. Check GPKG
  bytes against BINPKGMD5 before installing and verify CPV, SLOT, USE,
  BUILD_TIME and BINPKGMD5 in the resulting VDB. Check the entire package
  set against the fresh 304-package base plus the planned additions.
  This does not reconstruct incidental packages or a full runtime closure.
* Import the filtered base without the repository, caches, home contents
  or Portage signing material. The runner uses an empty Docker client
  configuration, `--pull never`, `--network none`, no new privileges and
  `docker cp`. It checks network mode, absence of mounts and supplied
  environment before each start. It removes each guest and the temporary
  image on exit. Only build tools and configure probes run. The five
  applications are never installed or launched.

## Results and scope

| media-sound CPV | Compile A | GPKGs | Units | Probes excluded | Identical BFD links |
| --- | --- | ---: | ---: | ---: | ---: |
| grip-4.2.4-r1 | grip-4.2.4.tar.gz | 35 | 17 | 7 | 1 |
| lxmusic-0.4.7-r2 | lxmusic-0.4.7.tar.xz | 38 | 4 | 12 | 1 |
| qsampler-1.0.0-r1 | qsampler-1.0.0.tar.gz | 49 | 22 | 19 | 1 |
| ripperx-3.0.2 | ripperx-3.0.2.tar.gz | 33 | 34 | 15 | 17 |
| seq24-0.9.3-r1 | seq24-0.9.3.tar.bz2 | 39 | 29 | 10 | 1 |

Observed SHA-256 of the primary ELF after both compile and replay.
The per-CPV JSON includes all 16 additional RipperX hashes.

```text
5953476144e6614ba0e2e406a29c6631ecebbec123a3d172ec9b66f9059546f1  grip
3eed4bd7f4e6e567f27551eeb6d277fb01e620c8d5e60929826c1c8dcb08869c  lxmusic
06bdd3805fae729d455fe7f617d979a25dd494c17af5683341cdb42e548c138d  qsampler
99ddb56c3487936cb847a3e8e40fd835bf278bc24cf1f51e3fdb0afc98c5323c  ripperX
b0db9186eef8fdc2228d8b6bd6cf08664b9be77d3cb8e9d5b1f34db05b5cd426  seq24
```

* Check glib-genmarshal and glib-mkenums from glib-utils 2.88.4.
  The GTK guests also check the intltool commands and Perl XML::Parser.
  itstool was absent in the snapshots and guests. No compile needed it.
  Complete Pango 1.58.2, Cairo and shared-mime-info 2.5.1 before GTK.
  Install GdkPixbuf and gtk-update-icon-cache, check the MIME cache,
  then install GTK and its wrappers. Cairo is 1.18.4-r1 except for
  seq24's 1.18.6.
* Grip uses GTK 2, cdparanoia and id3lib. RipperX uses GTK 2, TagLib and
  NLS. Its links include ripperX, 15 plugins and the plugin tester.
* LXMusic failed both release builds and has no runtime row. Combine the
  GTK 3 and XMMS2 dependency lists with its own snapshot. Its configure
  needs intltool despite the missing BDEPEND. Use Grip's pinned intltool
  and XML-Parser. Rebuild xmms2-0.9.7 with server, mad, vorbis and
  python_single_target_python3_14. Its optional Git version probe reports
  missing git when building the release tarball.
* QSampler uses Qt 6 and libgig. Rebuild qttools-6.11.3 including Gentoo's
  LLVM 22 patch with assistant, linguist, llvm_slot_22, opengl, qdbus,
  widgets and zstd. For both rebuilt dependencies, the recorded GPKG
  wasn't available. Require the recorded CPV, SLOT and USE, with the
  base release `-O2 -pipe`. Their original build times and binary hashes
  are not reproduced.
* seq24 uses gtkmm 2.4 and ALSA with JACK and LASH disabled. Only forward
  declarations survive in midibus_portmidi.cpp on Linux. GCC omits its
  DWARF at plain `-g`. Append `-g3` only to that object through MAKEFILES.
  Its 39-byte `.debug_info` records a `-g -g3 -O0` producer.

## Verification

The pilot runs `ebuild clean compile` with GCC 16.2.1_p20260926,
`-O0 -g -pipe` for C and C++, and unchanged linker flags including
`-Wl,-O1`. Require nonempty DWARF for every direct target object and a
matching set of compilation units in each final ELF. The last optimization
must be `-O0`, with literal `-g` and debug enabled. The 106 units exclude
toolchain startup files and dependency libraries.

For every final link, verify the stored input bytes and restore just
the recorded paths under a new root inside a separate verification guest.
Check the GCC plugin and run the unmodified GNU ld.bfd 2.47 as uid 65534
in that chroot. Require exit zero, the recorded size and SHA-256, and
direct byte equality with the compile output. The linker SHA-256 is
`fde108f718d71b7e472a8bb78a5d0053cbd8c049c03cc3b82d734c747f48ffbf`.
This checks a relink of each capture. Separate recompilations may differ.
No application or playback tests, Bald comparison, redistribution review,
packing or upload.
