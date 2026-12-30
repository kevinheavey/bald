# W33Sound debug retries

Run from the Bald root on Linux x86-64. Use a private scratch directory
outside Git with one writer. The Docker daemon must be disposable and
local at `/var/run/docker.sock`. The commands below use Bash, Python 3.12,
uv, curl, GNU tar, zstd, GNU readelf and Docker. Keep the cache, captured
objects, logs and reports private.

## Reproduce

First prepare the isolated Python environment and fetch public inputs.
Only these setup steps need network access.

```bash
set -euo pipefail
umask 077
unset HF_TOKEN
s=scripts/gentoo-corpus/debug/retries/W33Sound
w=$(mktemp -d)
export UV_CACHE_DIR="$w/uv-cache" UV_NO_CONFIG=1
uv venv --no-project --python "$(command -v python3)" "$w/venv"
p="$w/venv/bin/python"
uv pip install --python "$p" --only-binary :all: --index-url https://pypi.org/simple \
    pyarrow==23.0.1 pyelftools==0.32 zstandard==0.25.0
"$p" -B "$s/stage.py" "$w" --fetch
```

Then run offline. Use a fresh output path each time. The full evidence
test expects all five builds and the clean verification guest.

```bash
bash "$s/run.sh" "$w" "$w/run"
W33_CACHE="$w" W33_RUN="$w/run" "$p" -B "$s/test_w33sound.py" -v
"$p" -B scripts/gentoo-corpus/debug/producer_gate.py \
    --captures "$w/run/recaptured" >"$w/producers.json"
```

`run.sh` stages its own inputs. These optional commands stage one job
without Docker, build one job, repeat the static checks and repeat the
clean linker comparison using only that job's saved capture.

```bash
cpv=media-sound/wavbreaker-0.16
python3 -B "$s/stage.py" "$w" "$cpv" --stage "$w/inputs"
bash "$s/run.sh" "$w" "$w/one" "$cpv"
python3 -B "$s/verify.py" "$w/plan.json" "$w/one/recaptured/media-sound__wavbreaker-0.16" >"$w/static.json"
bash "$s/run.sh" --check "$w/one/recaptured" "$w" "$w/recheck" "$cpv"
```

Pass distinct exact CPVs after the cache root before `--fetch` to limit
downloads. Run `python3 -B "$s/test_w33sound.py"` without the two W33
variables for the self-contained controls.

## Inputs

* `kheavey/gentoo-linker-corpus` at `74401795299e7be1654b8dd0f72a8b41ab0f639e`
  supplies the release tables and `gentoo-debug/recovery-20261230/w001/part-01`.
  The pilot checksums authenticate provenance, the base filter, configure
  and compile scripts. The checkout's `collect.py` and `ld-capture.py` must
  match the pilot. Staging generates the stricter wrapper from
  [capture_archives.py](../../capture_archives.py) and checks its digest.
* `kheavey/gentoo-linker-corpus-sources` at `d816a027f196fc4fa25e17e3fa50815deac0e394`
  supplies the configuration and source indexes and selected archives.
  Gentoo tree `57dec8dc002a965c647f8d7acd4ffb459e7a31fc` supplies the
  ebuilds, patches and Manifests. Stage checks the SHA-256s of the tree,
  ebuilds and distfiles plus each DIST size, BLAKE2B and SHA512.
* The uncompressed base SHA-256 is
  `856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843`.
  The [GPKG pins](dependencies.tsv) include both variants of Pango 1.58.2.
  Runtime rows supply the object hashes. The object index supplies pack
  ranges. Verify decompressed size, SHA-256 and the target snapshot's
  BINPKGMD5 before use. The canonical `plan.json` SHA-256 is
  `c1dca449d8e7a65d2cbd64a9ae34abd88fb6e46737f06d8cce6218b0ade902f3`.
  `--fetch` reconstructs it from the pinned tables. Staging verifies the
  lock and cached bytes independently of network access.

| Exact CPV | Compile-phase `A` | Distfile SHA-256 |
| --- | --- | --- |
| media-sound/alsamixergui-0.9.0.1.2-r5 | alsamixergui-0.9.0rc1-2.tar.gz | `6053a352580fa90fc5d35a2edce138759726acd72283ff6797cf7720632481cd` |
| media-sound/aqualung-2.0-r1 | aqualung-2.0.tar.gz | `44ffe9d808bb4314076884f91f8ece284a6f924500e631d12225906bdbf8081a` |
| media-sound/gmorgan-0.79-r4 | gmorgan-0.79.tar.gz | `eccdff6d0de745f469e45220de2b41764c0e591eb894695c24ce07cc2a65b1cf` |
| media-sound/horgand-1.14-r3 | horgand-1.14.tar.gz | `836b3a8608953bb3bb37151947eb6236c557a9efde10e4bae1ecad46fc325e8e` |
| media-sound/wavbreaker-0.16 | wavbreaker-0.16.tar.gz | `5595291fba10e15f7c9ae24787732353d3c11bc3b2174e83631a6304a397490d` |

## Build and failure controls

Use a separate filtered guest per target. The launcher clears the Docker
client environment, uses an empty config, disables pulls and networking,
and copies inputs with `docker cp`. It checks and records isolation in
`isolation.jsonl` before starting each guest. The exit trap removes the
guest and imported image. All Portage commands run inside the guests.

Index only exact local binary atoms with `--usepkgonly --nodeps`.
Preserve each binary's USE settings and apply the release `package.use`.
Build `x11-base/xorg-proto-2025.1` from the ebuild's upstream
`xorgproto-2025.1.tar.xz` (SHA-256
`56898c716c0578df8a2d828c9c3e5c528277705c0484381a81960fe1a67668e8`).
These headers are absent from the pinned source index.

With just the runtime GPKGs and X11 headers, alsamixergui and gmorgan
compiled successfully. The following three controls each returned 1
during configure. Reproduce them with the same cache.

```bash
rc=0
bash "$s/run.sh" --baseline "$w" "$w/control" \
    media-sound/aqualung-2.0-r1 media-sound/horgand-1.14-r3 media-sound/wavbreaker-0.16 || rc=$?
test "$rc" = 1
for pf in aqualung-2.0-r1 wavbreaker-0.16; do
    grep -F "Package 'shared-mime-info', required by 'gdk-pixbuf-2.0', not found" \
        "$w/control/media-sound__$pf/build.log"
done
grep -F 'aconnect not installed!' "$w/control/media-sound__horgand-1.14-r3/build.log"
```

* Aqualung's Autoconf and Wavbreaker's Meson both failed the GTK+ 3
  pkg-config check. Configure `x11-misc/shared-mime-info-2.5.1` from
  `shared-mime-info-2.5.1.tar.bz2` (SHA-256
  `b75b420da9b0be9a3d99b1bee6ed87957b56ab54583ac1a97fbd0dc98ddddb25`).
  Copy only its generated, hash-checked `shared-mime-info.pc` for GdkPixbuf.
  Epoxy also needs EGL and GL metadata. The matching `media-libs/libglvnd-1.7.0`
  with X comes from `media-sound/rhythmbox-3.4.9-r2` runtime evidence.
  Keep Pango without X in these two guests and merge GTK+ last.
* Horgand checks the path for `aconnect`. Compile `media-sound/alsa-utils-1.2.16`
  from `alsa-utils-1.2.16.tar.bz2` (SHA-256
  `092399d5e8749a1d5e188e393157521cec4b75693b60ebb79bbce728cff2232c`)
  with its matching `media-libs/libsamplerate-0.2.2`. Copy the real
  `seq/aconnect/aconnect` for the path check without running it. The
  FLTK jobs use Pango with X. Alsamixergui also declares alsa-utils
  but its compile phase succeeds without the utility.

## Evidence and limits

The filtered base uses `default/linux/amd64/23.0`, GCC 16.2.1_p20260926,
glibc 2.43-r7 and GNU ld.bfd 2.47. For the targets the pilot runs
`ebuild clean compile`. Both `CFLAGS` and `CXXFLAGS` are `-O0 -g -pipe`.
`LDFLAGS` stays `-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs`.
The linker optimization is independent of compiler optimization. The
tree's gmorgan patch retains CXXFLAGS after fltk-config. Horgand's ebuild
overrides the upstream optimization at make time. Aqualung's application
debug switch stays off. No additional target patch was needed.

| Output | GPKGs per job | Direct objects | Thin members | Release provider hashes | Observed GNU ld SHA-256 |
| --- | ---: | ---: | ---: | ---: | --- |
| alsamixergui | 23 | 3 | 0 | 22 | `c3e10aae2afc4fa456d5b0dd7070a42ea5d04d97114bcc419fdf7ce8799b0ded` |
| aqualung | 28 | 37 | 0 | 36 | `1b629bddaa72588259214a2bc7b3f834e8e1551dbe856ad83f4c5d65e1256bf9` |
| gmorgan | 23 | 15 | 0 | 43 | `1e81c7af98495538615fed75dbfd39c84e9867baadcc064e2ad5df0ccb46fdc1` |
| horgand | 36 | 10 | 0 | 42 | `c1b27cdd3c37614951ed7670dcef9d7628979233e9ac8ba782ff13d567018e7c` |
| wavcli | 29 | 4 | 14 | 21 | `250ba495211addd8bde46ee7530d652a29661479cb69c0b1fe5611e9dfc2009a` |
| wavbreaker | 29 | 11 | 14 | 32 | `e97c2fe69180389b3342dc58be0bce40d5415ba4f7b21d3ec99867871e15ec07` |

Inspect `run/media-sound__PF/{recipe.json,build.log}`,
`run/recaptured/media-sound__PF` and `run/reports/media-sound__PF.json`.
The checks require consistent compile-phase `A`, the cached archive's
in-guest digest, effective flags and USE, the base's 304 installed identities,
the exact extra binaries and X11 header USE. Match each shipped link's
package operands and all release owner and hash pairs. The two Wavbreaker
links share the 14 members of `libwavbreaker.a`. Across all six links
94 distinct package objects had nonempty debug info and final `-O0`
and `-g` in every DWARF producer. Configure probes are excluded, including
Aqualung's failed `floor` and `-lsndio` probes.

`compare.py` uses a fresh offline guest. It verifies the reference linker
and plugin, restores each link into an empty directory and runs GNU ld
as an unprivileged user in that chroot. Each output must match its own
capture's ELF kind, size and SHA-256. A changed output digest failed this
control. The table gives local observations. Keep fresh results with
their own captures.

This is a compile-only subset of the installed release snapshots.
Normal build tools and configure probes run. No target installation,
application execution, runtime test, shard assembly, licensing review
or publication is part of this recipe.
