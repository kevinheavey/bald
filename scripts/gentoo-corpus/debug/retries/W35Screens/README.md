# W35Screens offline debug retries

Run from the Bald root on a disposable amd64 Linux worker. Use Bash, GNU
coreutils, Python 3.12, PyArrow 22.0.0, curl, zstd and a local Docker Engine
(tested with 28.4.0). Keep the private cache outside Git, with one writer.
Allow at least 12 GiB free for the cache, temporary files, Docker layers
and results. A VFS daemon copies the base for each guest.

```bash
set -euo pipefail
umask 077
d=scripts/gentoo-corpus/debug/retries/W35Screens
w=$(mktemp -d)
echo "$w"
python3 -B "$d/test_w35screens.py"
python3 -B "$d/stage.py" "$w/cache" --fetch

# Offline from here
bash "$d/run.sh" "$w/cache" "$w/batch"
W35_RESULTS="$w/batch" W35_CONTROL_CACHE="$w/cache" python3 -B "$d/test_w35screens.py" -v
bash "$d/run.sh" --replay-from "$w/batch/recaptured" "$w/cache" "$w/recheck"
```

Only `--fetch` needs public HTTPS. Retry the command with the same cache
after a temporary network failure. A corrupt file fails verification.
`W35_RESULTS` audits a completed five-package build. The optional
`W35_CONTROL_CACHE` also runs an offline negative control. It replaces the
recorded output SHA-256 in a private copy of the Screenshot capture with
zeroes and requires BFD verification to reject it.

Pass one or more exact CPVs after the
cache on fetch or after the output path on run to limit the batch.
Use a new output directory each time. To inspect the plans without Docker,
run `python3 -B "$d/stage.py" "$w/cache" --stage "$w/plan"`. Each run
rechecks its inputs from cache, even on a replay.

Gentoo rotates its binary mirror. If a pinned support package expires,
use `--source-tools` consistently for fetching, running and replaying.
This explicitly rebuilds the extra tools from the pinned ebuilds. It
never selects a newer package or a different build of the same version.

```bash
python3 -B "$d/stage.py" "$w/cache" --fetch --source-tools
bash "$d/run.sh" "$w/cache" "$w/from-source" --source-tools
W35_RESULTS="$w/from-source" python3 -B "$d/test_w35screens.py"
```

## Inputs and build order

* `kheavey/gentoo-linker-corpus@74401795299e7be1654b8dd0f72a8b41ab0f639e`,
  pilot `gentoo-debug/recovery-20261230/w001/part-01`. Verify the release
  indexes, pilot checksums, provenance, base tar, Gentoo tree
  `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`, pilot helper scripts and
  checkout copies of `collect.py` and `ld-capture.py`.
* `kheavey/gentoo-linker-corpus-sources@d816a027f196fc4fa25e17e3fa50815deac0e394`
  supplies each USE-specific recipe and its archives through `sources.py`.
  Check the ebuilds, patches, metadata and Manifest DIST lines against
  the tree. Recheck the archive SHA-256s inside the guest, then require
  the compile phase's `A` to match the recipe. The pilot copies that
  hook's value into `effective.json`. Check both files. For tool
  sources outside the mirror, use the pinned tree Manifest size,
  BLAKE2b and SHA-512.
* Match runtime GPKGs to the target snapshot. Check the object SHA-256
  after range decompression and require the recorded BINPKGMD5. Where
  the GTK runtime list lacks GL headers for epoxy, use Fotowall's exact
  libglvnd with X. Take matching GI and AppStream packages from
  `app-arch/file-roller-44.7` only when the target has the same CPV,
  USE, SLOT, build time and package hash. Keep EOG's JPEG-enabled
  GdkPixbuf separate from the other GTK builds.
* `support.json` locks extra Gentoo 23.0 x86-64 GPKGs by path and SHA-256.
  Check BINPKGMD5 against each target again. Cython 3.3.1 and lxml 6.1.3
  are built from source for itstool on EOG, EOM and gThumb. Check CPV,
  USE and SLOT for source builds. Their build times and binary hashes
  cannot attest to the original binhost build. The exact gtk-doc-am
  macros are already in the 304-package base.
* Merge Cairo, Pango, shared-mime-info and glib-utils before GdkPixbuf
  and GTK. Check the MIME cache, pkg-config and GLib generators before
  GTK. Check itstool where needed and AppStream on gThumb. Log intltool
  availability. Neither intltool-update nor intltool-merge is present
  or required by these configurations.

## Evidence

Each target uses Portage `ebuild clean compile` with the pilot amd64 23.0
profile, GCC 16.2.1 and GNU ld.bfd 2.47. Keep `-O0 -g -pipe` for C and C++
and `-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs` for linking.
The table counts distinct target objects by SHA-256, including local
archive members. Configure probes are separate.

| CPV | Compile-phase A | Extra GPKGs¹ | Shipped | Tests | Objects |
|---|---|---:|---:|---:|---:|
| media-gfx/eog-50.4 | eog-50.4.tar.xz | 45 | 5 | 0 | 50 |
| media-gfx/eom-1.28.1 | eom-1.28.1.tar.xz | 42 | 3 | 0 | 50 |
| media-gfx/fotowall-1.0_p20241107 | fotowall-1.0_p20241107-d31d3960.tar.gz and fotowall-1.0_p20241107-patchset.tar.xz | 38 | 1 | 0 | 152 |
| media-gfx/gnome-screenshot-41.0-r1 | gnome-screenshot-41.0.tar.xz | 33 | 1 | 0 | 13 |
| media-gfx/gthumb-3.12.12 | gthumb-3.12.12.tar.xz | 43 | 32 | 5 | 361 |

¹ GPKGs above the clean base in the default mode. Across all five
trials BFD reproduced **42 shipped and five test links** byte for byte.
The 626 distinct target objects include EOG's external thin archive
member and 46 ordinary archive members in EOM. gThumb reuses objects
across its 37 links. Exclude 40 configure probes, including two
unsuccessful feature checks.

* EOG builds the five native Ninja targets. EOM keeps introspection
  enabled at configure time and suppresses GIR and typelib generation
  at compile time. This avoids scanning the new libeog and launching
  `./eom` via the scanner. Both retain the release USE.
* Fotowall uses the Qt 6 variant and the supplied patchset and translations.
* GNOME Screenshot's two X11-only files produced no DWARF with X disabled.
  Append `-g3` for this package. Both empty units then have a producer,
  `.debug_info`, `-g` and final `-O0`.
* gThumb's ebuild adds `-DGENTOO_GTK_HIDE_X11` to CFLAGS only. Its five
  test links are replayed separately from the shipped application and
  extensions. No target program or test is executed.

## Verification and limits

The runner copies inputs to fresh network-disabled containers with
no mounts or credentials. It imports only the filtered verified base.
Each replay guest starts clean. Reuse `check_capture.py` for metadata,
link classification, SHA-256 and DWARF checks and `replay.py` to restore
inputs at the captured paths. For each link, invoke the digest-checked
base BFD as UID 65534 in a new chroot containing those inputs and the
trusted linker bundle. Check the GCC plugin against the clean base.
Require exit zero and the recorded ELF kind, machine, size and SHA-256
for every shipped and test output from the release full-build inventory.
Require every target compilation unit to have a DWARF producer with
literal `-g`, enabled debug and final optimization `-O0`. Compare the
producer counts in the replayed ELF against the direct inputs and
local archives, allowing unselected archive members.

Keep `recaptured/media-gfx__*/` private. Inspect `build.log`, the raw
`capture.tar`, `verify.log` and the successful `report.json`. Failure
returns nonzero and can leave a partial report. Each report includes
per-link reference and actual hashes, object producers, probes, source
tool exceptions and omitted snapshot entries. Replay compares a new
debug capture with its own recorded link. Rebuilding independently can
change bytes. The minimal `--nodeps` layers cover compilation only.
Runtime installation, Bald comparisons, notice and owner review,
packing and publication are outside this retry.
