# Offline GKrellM plugin retries

These six x86-64 Gentoo builds stop at `ebuild … clean compile`. Each capture
has one successful GNU ld shared link. The runner saves the original plugin
and replays the unedited capture in a clean guest. All six replays matched
the original files byte for byte.

## Local run

Use a disposable Linux x86-64 Docker Engine on /var/run/docker.sock with
space for the private cache (about 2.4 GiB), runs and Docker layers. Allow
20 GiB free for a VFS daemon. The tested host had Bash 5, GNU coreutils,
Python 3.12 with PyArrow 27.0.0, curl, zstd and Docker 28.4.0. The pilot
supplies the build and replay tools. Run from this checkout's root. Keep
the scratch directory private and outside Git.

```bash
set -euo pipefail
umask 077
r=scripts/gentoo-corpus/debug/retries/W35Gkrell
w=$(mktemp -d)
echo "$w"
# If PyArrow is missing, put it in scratch with uv.
# uv --no-config --no-cache pip install --target "$w/py" --only-binary :all: --no-deps pyarrow==27.0.0
# export PYTHONPATH="$w/py"

# Only this input preparation step needs public network access.
python3 -B "$r/retry.py" "$w/cache" --fetch

# From here on, use the verified local cache only.
bash "$r/run.sh" "$w/cache" "$w/build"
W35_GKRELL_RUN="$w/build" python3 -B "$r/test_w35gkrell.py" -v
bash "$r/run.sh" --replay "$w/build" "$w/cache" "$w/replay"
for proof in "$w/build"/recaptured/*/evidence.json; do
    cmp "$proof" "$w/replay/recaptured/$(basename "$(dirname "$proof")")/evidence.json"
done
```

Each output directory must be new. Append one or more exact CPVs to either
runner command to select a subset. Omit W35_GKRELL_RUN to run only the
stdlib fixtures. Reuse a cache by keeping its path. A missing input fails
offline staging. A hash failure stops even the fetch step. Replace a bad
cache entry with a fresh verified download before retrying.

Read `seed/inputs.json` for all pins, archive names and omitted packages.
See `prepare.log` for the common layer, then
`recaptured/x11-plugins__<PF>/{build.log,corpus.tar,verify.log,evidence.json}`
for each target. The replay-only mode reads the previous raw tars and
writes new evidence and verifier logs. A failed compile or replay makes
the runner exit nonzero. Retain logs and raw captures privately. No build
tree, cache or capture is needed in Git.

## Inputs and build boundaries

* Public Hugging Face dataset `kheavey/gentoo-linker-corpus` at
  `74401795299e7be1654b8dd0f72a8b41ab0f639e`, pilot
  `gentoo-debug/recovery-20261230/w001/part-01`.
  Sources `kheavey/gentoo-linker-corpus-sources` at
  `d816a027f196fc4fa25e17e3fa50815deac0e394`. The runner reuses the
  repository's retry_plan pins, GlibDeps digest and range helpers, the
  pilot's filter, configure and compile scripts, and the matching Bald
  shim and collector. It verifies SHA256SUMS, provenance, base, tables,
  Gentoo tree `57dec8dc002a965c647f8d7acd4ffb459e7a31fc` and payloads.
* Each plugin has a unique source configuration matching its CPV and USE.
  Both archive and ebuild digests are checked. The capture_archives wrapper
  records compile-phase `A`. The runner rehashes the distfile after the build.
  Verification requires agreement with both the raw observations and the
  effective metadata.
* The local Docker client uses an empty config. Every guest uses
  `--network=none --pull=never --security-opt=no-new-privileges` with a
  6 GiB memory and 512 PID limit. The runner checks network mode, empty
  mounts and configured environment, and unprivileged Docker mode before
  starting guests. It copies inputs and streams captures without any
  host volume or socket inside. It creates an untagged local image of the
  dependencies, uses a new container per plugin and removes its own
  containers and images on exit. The verifier uses the clean pilot base.
  Only build tools, package build hooks, normal configuration probes and
  verification tools run. No plugin is installed or loaded and no desktop,
  GKrellM, audio or Bluetooth application or service is launched.

## Dependency choices and limits

The release has flat installed snapshots. This is a compile-only subset
using `--nodeps`. All 304 base package identities must match the target
snapshot. For each added binary the donor must match the target on CPV,
USE, SLOT, BUILD_TIME and original BINPKGMD5. Equal-USE substitutions are
rejected. The verifier checks the complete installed set, including
binary build times and public MD5s. Staging verifies every public SHA-256.

* The 26 runtime dependencies of gkrellshoot plus libjpeg-turbo, libICE,
  libSM and gobject-introspection are shared. Donors for the extra packages
  are qlcplus, file-roller and sobexsrv. Only gkrellmss gets ALSA and FFTW.
  Only gkrellm-bluez gets BlueZ. The exact variants and donors are listed
  in `seed/inputs.json`.
* For 32 of the 33 GPKGs the published bytes match the snapshot MD5.
  For net-wireless/bluez-5.87 the public archive contains a sanitized
  `<kernel-release>` marker. The original MD5 is
  `45bf759f51dce60bd7756e24d1f24e01`. The public object is pinned separately
  to SHA-256 `b6438b531304f0fe7d1f7401639b1642e8f4bef1239a6972923ba3d2eb7bb81d`
  and MD5 `1b574336074fbd5310099c4d31ea998f`. The original private bytes
  cannot be verified here. Configure finds BlueZ but the final plugin
  link has no libbluetooth operand.
* Eight support packages are rebuilt with the pinned CPV, SLOT and USE.
  Their original binary digests and times are not reproduced. The
  xorgproto, Devel-CheckLib, intltool and docutils archives come from
  Gentoo distfiles with fixed SHA-256 and tree Manifest checks. XML-Parser,
  GLib, shared-mime-info and GKrellM archives come from the sources dataset.
  glib-utils uses the GLib tarball. The runner requires glib-genmarshal,
  glib-mkenums, intltoolize and intltool-merge. itstool is absent in all
  six snapshots and checked absent in the guest.
* Use shared-mime-info from source because the standalone binary has a
  different identity. Check the MIME cache, Cairo, Pango and GDK-Pixbuf
  before installing GTK 2.24.33-r4. Rebuild GKrellM 2.5.1 with the target
  snapshot's `X nls server ssl` from the same tar and ebuild as the indexed
  server configuration. Check its pkg-config metadata and client header.
* The six compile roots have 342–344 packages. Each omits 70–73 other
  snapshot dependencies, excluding the plugin itself. The omissions include
  account packages and runtime helpers. The Perl build warns about missing
  LWP::UserAgent and the docutils documentation build lacks Pygments.
  Runtime behavior and full installations are untested. This run covers
  GNU BFD only. Redistribution review, packer approval and shard validation
  remain separate steps.

## Plugin changes and verification

* The Gentoo patches for gkrellaclock and gkrellfire remove the `OBJS`
  assignment but still link `$(OBJS)`. Both original LLD outputs were
  4,688 bytes and lacked the plugin object. Supply `OBJS=$PN.o` only
  during compile.
* GCC 16's default C23 rejects old callback declarations in gkrellm-bluez
  and gkrellmss. Use GNU17 via a package environment for BlueZ and a
  Portage user patch for gkrellmss. The latter removes a late `-O2` and
  makes its custom configure tests link-only to avoid audio access.
  Require libasound and libfftw3 in the resulting plugin's dynamic entries.
  gkrellshoot already selects GNU17 in the tree. Wireless needs no change.
* Require `-O0 -g -pipe` in CFLAGS and CXXFLAGS, with the GNU17 CFLAGS
  suffix for BlueZ and shoot. Keep the pilot linker flags including
  `-Wl,-O1`. Inspect the expected 15 direct x86-64 ET_REL files for DWARF,
  literal `-g` and final `-O0`. Require the same producers in the linked
  shared objects and a defined, exported `gkrellm_init_plugin`.
* The verifier uses check_capture classification and input checks plus
  replay.py restoration. It excludes 15 BlueZ and two gkrellmss configure
  probes. It checks the captured inputs against the store and every
  non-target input against the clean base or pinned GPKG payload.
  Each link gets an empty chroot inside Docker with restored inputs,
  trusted loader and GNU BFD 2.47 (SHA-256
  `fde108f718d71b7e472a8bb78a5d0053cbd8c049c03cc3b82d734c747f48ffbf`).
  The linker runs as uid/gid 65534. Require a zero exit, a byte comparison
  against the captured plugin and an unchanged raw record digest.
  This uses no bubblewrap mounts. Evidence is local to this retry.
  The stock check_capture.py metadata allowlist excludes the GNU17 suffix
  on BlueZ and shoot. This verifier checks those two exact CFLAGS locally
  and leaves the shared checker unchanged.

### Observed plugin outputs

The table reports original and replayed output SHA-256. Raw record
digests include run-specific metadata and are recorded separately in
`evidence.json`.

| x11-plugins PF | Compile A | Plugin | Objects | Bytes | SHA-256 |
| --- | --- | --- | ---: | ---: | --- |
| gkrellaclock-0.3.4-r2 | gkrellaclock-0.3.4.tar.gz | gkrellaclock.so | 1 | 82600 | `e4463597c4a95860ca3174a574e62a9005f49de9efa2140c0a9e4636a3089e95` |
| gkrellfire-0.4.2-r2 | gkrellfire-0.4.2.tgz | gkrellfire.so | 1 | 66800 | `d087f8a0edef5d84c84ce2dc9b08e5b7fbd6f7a8a6953086c112d8c5296eb47f` |
| gkrellm-bluez-0.2-r3 | gkrellm-bluez-0.2.tar.gz | gkrellmbluez.so | 6 | 161864 | `bb222f054d3694de483685593efc99ea96bc3e1f6b3dfbd61c07916472b9f222` |
| gkrellmss-2.6-r5 | gkrellmss-2.6.tar.gz | gkrellmss.so | 5 | 188672 | `97a01ec9e25b80682468b6e03b56fe50de79246f480aca05aac59a3a3669abf9` |
| gkrellmwireless-2.0.3-r3 | gkrellmwireless-2.0.3.tar.gz | wireless.so | 1 | 70168 | `cfd62337a6d7a84fe365a7ad11c0894380a97d3cab951b706352f345d1808bb9` |
| gkrellshoot-0.4.4-r5 | gkrellshoot-0.4.4.tar.gz | gkrellshoot.so | 1 | 133304 | `4e93724afe32600b8838b0f620b389a3530373576833e8e46247e37ca8864d3e` |
