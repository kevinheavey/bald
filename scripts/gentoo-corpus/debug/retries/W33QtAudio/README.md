# QtAudio debug retries

Run from the Bald root on Linux amd64 with Bash, Python 3.12, curl, zstd,
GNU readelf and local Docker on `/var/run/docker.sock`. The examples use uv
to keep Python packages in a private venv. Use a filesystem outside Git
with room for a 2.9 GiB cache, temporary files and Docker layers. Give
the cache one writer and choose a new output directory for each attempt.

```bash
set -euo pipefail
umask 077
s=scripts/gentoo-corpus/debug/retries/W33QtAudio
w=$(mktemp -d)
echo "$w"
# These are the only network steps. Use a scratch venv if needed.
uv venv --python "$(command -v python3)" "$w/venv"
uv pip install --python "$w/venv/bin/python" pyarrow==22.0.0 zstandard==0.25.0 pyelftools==0.32
export PATH="$w/venv/bin:$PATH"
env -u HF_TOKEN -u HUGGING_FACE_HUB_TOKEN python3 -B "$s/stage.py" "$w/cache" --fetch

# Offline. The runner stages and rechecks every input before Docker import.
bash "$s/run.sh" "$w/cache" "$w/run"
W33_QTAUDIO_RUN="$w/run" python3 -B "$s/test_w33_qtaudio.py" -v
python3 -B "$s/../../producer_gate.py" --captures "$w/run/recaptured" > "$w/producers.json"
```

For one package pass the exact CPV before `--fetch` or `--stage`, or after
the two paths to `run.sh`. For example, after fetching all five, inspect
one plan without Docker, then retry that package in a fresh guest.

```bash
cpv=media-sound/qsynth-1.0.2-r1
seed=${cpv//\//__}
python3 -B "$s/stage.py" "$w/cache" "$cpv" --stage "$w/plan"
bash "$s/run.sh" "$w/cache" "$w/single" "$cpv"
python3 -B "$s/verify.py" "$w/single/$seed/retry.json" "$w/single/recaptured/$seed"
```

Run `python3 -B "$s/test_w33_qtaudio.py"` for the offline fixture tests
alone. The live test needs all five completed captures. The separate
producer gate uses pyelftools and zstandard.

## Pinned inputs and settings

The existing Qt and source helpers check the following public inputs.

- `kheavey/gentoo-linker-corpus@74401795299e7be1654b8dd0f72a8b41ab0f639e`,
  pilot `gentoo-debug/recovery-20261230/w001/part-01`. The pilot checksum
  list pins the helpers and provenance, including the base tar
  `856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843`
  and Gentoo tree `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`.
- `kheavey/gentoo-linker-corpus-sources@d816a027f196fc4fa25e17e3fa50815deac0e394`.
  Select the exact release USE set. Match the ebuild, package files and
  Manifest DIST lines against the tree. [targets.json](targets.json) pins
  each archive and the SHA-256 of the complete sorted `retry.json`, which
  records the recipe, source and binary hashes, pack offsets, sizes, USE
  and package.use settings.

Runtime subsets omit Qt Linguist tools. Match `packages.parquet` installed
CPV, USE, SLOT, BUILD_TIME and BINPKGMD5 to other release jobs with a
`runtime.parquet` binary for that exact build on the same base. Join its
SHA-256 to `objects.parquet` and verify the decompressed GPKG against both
hashes. Never substitute a rebuild just because the version and USE match.

| Targets | Qt Tools 6.11.3 provider job | Qt SVG 6.11.3 provider job |
| --- | --- | --- |
| KMetronome, VMPK | kde-apps/kde-dev-utils-26.08.3 | media-sound/kmetronome-1.4.1 |
| QjackCtl, QSynth | app-crypt/xca-2.9.0-r2 | app-admin/calamares-3.4.2-r1 |
| QMidiArp | app-crypt/xca-2.9.0-r2 | Unneeded |

KMetronome and VMPK use the OpenGL/Wayland QtBase 6.11.3-r2 build.
KMetronome uses Drumstick 2.11.1 with ALSA enabled. VMPK uses the build
without ALSA and the base's DocBook XSL stylesheets 1.79.1-r4.
The remaining targets use the non-OpenGL QtBase variant. QjackCtl and
QMidiArp use JACK2 1.9.22. QSynth enables ALSA with FluidSynth 2.5.7.
The base provides CMake 4.3.6 and Ninja 1.13.2-r1. Portage installs the
selected GPKGs with dependency solving disabled. This is a compile subset.

For VMPK's manual page also stage the schema from
`app-text/docbook-xml-dtd-4.4-r3`. The release installed it, but the
base lacks version 4.4 and the runtime set has no binary for it. The
ebuild URL returned HTTP 404. [stage.py](stage.py) fetches the same
96,107-byte ZIP from OASIS and checks its pinned SHA-256 and the Gentoo
Manifest's SHA-512. Unpack only the DTD, modules and entities in VMPK's
guest. This auxiliary input stays separate from the target distfiles.

Use the pilot's amd64 23.0 profile, GCC 16.2.1 20260926, GNU ld.bfd 2.47,
`MAKEOPTS=-j4`, `CFLAGS=CXXFLAGS=-O0 -g -pipe` and the release linker
flags `-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs`. The linker
has its own optimization level. Gentoo's cmake.eclass removes the
hardcoded Release choice in QjackCtl and QSynth and clears CMake's
RelWithDebInfo optimization flags. Leave their debug USE flags off to
avoid enabling AddressSanitizer. QMidiArp's ebuild disables stripping.
The only extra CMake option exports the compile commands.

## Checks and results

Each container starts from the verified filtered base with networking
disabled, no host mounts, an empty Docker client configuration and no
forwarded credentials. Use `docker cp` for inputs and captures. The shared
`capture_archives.py` wrapper records only the target's compile-phase A
around the pilot's `ebuild clean compile`. Compare every observation with
the effective environment and pinned archive. The guest checks the
distfile hash again after compilation.

Under `$w/run`, keep each `media-sound__PF` directory with its
`recaptured/media-sound__PF` raw capture. Inspect `build.log`,
`guest.status`, `retry.json`, `evidence.json`, `relink.log` and
`relink.sha256`. A failed guest, verifier or relink fails the batch.
Treat all guest data as untrusted. The verifier checks the installed
binary identities, the final GCC driver options and the compile commands
against the direct link inputs. It verifies each stored input and the
final ELF against the captured hashes, then compares the multiset of
DWARF producers from all direct objects with the final compilation units.
Every unit must have enabled `-g` and final `-O0`.

A second clean guest uses `replay.restore` to reconstruct the selected
record in an empty directory. It copies the verified base linker and its
loader and libraries separately, changes root, runs only GNU ld on those
inputs and requires the original output SHA-256. This check is limited to
these five non-LTO links. Packaging, publication checks, license review
and running applications or their tests are outside this retry.

## Observations from the first build pass

All five ebuilds returned zero. There was one final link per CPV. Each
direct object supplied one GNU C++17 compilation unit with `-g -O0`.
The 72 excluded configure links included eight no-input
`ld --push-state --pop-state` probes that returned 1. No target link
failed. The table and hashes identify this pass. Rebuilds may differ.

| CPV | Providers | Compile A | Direct objects | .debug_info bytes | Probes (failed) |
| --- | ---: | --- | ---: | ---: | ---: |
| media-sound/kmetronome-1.4.1 | 43 | kmetronome-1.4.1.tar.bz2 | 17 | 6061771 | 5 (1) |
| media-sound/qjackctl-1.0.4 | 35 | qjackctl-1.0.4.tar.gz | 29 | 11696233 | 20 (2) |
| media-sound/qmidiarp-0.7.2 | 34 | qmidiarp-0.7.2.tar.gz | 30 | 9539138 | 10 (2) |
| media-sound/qsynth-1.0.2-r1 | 42 | qsynth-1.0.2.tar.gz | 23 | 7969545 | 32 (2) |
| media-sound/vmpk-0.9.1-r1 | 42 | vmpk-0.9.1.tar.bz2 | 18 | 8379494 | 5 (1) |

```text
6cc5a373da2af49720ba1580a494f3a3d3e2e767e8411a342ff4dc4a1eedddc1  src/kmetronome
7de1ebcc467dc6da8b565eb165fbcc001920f27c8db0ea8b8ae337f9b5e1e5d5  src/qjackctl
e33105585414fb0af166b4c1dd22a45aeb3a454ae633e0bbec95c72a515a68ee  src/qmidiarp
85423dd737958131fa06d1acf2067d9b1fe2c667878be345be6edcdca9108084  src/qsynth
9a5017557bf7898451dd1d978450b205d6bb2811fe5ba2ae643faae3c6d3f5c2  src/vmpk
```

The first batch returned 1 because the host verifier compared CMake's
absolute object names with GCC's relative `-o` paths literally. Resolving
both against each entry's directory let the original KMetronome capture
pass. The same pass exposed VMPK's missing DTD warning, which motivated
staging the schema above. QSynth's optional PipeWire probe found no
provider in the ALSA configuration.
