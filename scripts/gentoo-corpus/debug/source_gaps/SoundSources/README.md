# SoundSources

Use Python 3.11+, PyArrow and curl from the repository root with a trusted
scratch cache and a fresh output directory outside Git.

```sh
d=scripts/gentoo-corpus/debug/source_gaps/SoundSources
python3 -B "$d/resolve.py" --cache /tmp/sound-cache --out /tmp/sound-out
SOUND_OUT=/tmp/sound-out python3 -B "$d/test_sound_sources.py"
```

At kheavey/gentoo-linker-corpus revision
`74401795299e7be1654b8dd0f72a8b41ab0f639e`, 460 distinct release invocation
CPVs fell in the four assigned categories. Following the OCaml resolver,
an exit of zero in any of 399 gentoo-debug invocation tables removed 260.
Exact CPVs in kheavey/gentoo-linker-corpus-sources at
`d816a027f196fc4fa25e17e3fa50815deac0e394` removed another 174.
The resolver checks index digests and the source schema of
`gentoo-debug/recovery-20261230/w001/part-01`.

The Haskell resolver supplies the pinned Gentoo snapshot checksum and
recipe reader for `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`.
Review SRC_URI, USE, restrictions and the filename overrides again before
changing pins. For these recipes, the Libraries resolver's P.tar.gz rule
covers ordinary names. Hercules uses commit renames. virtiofsd and wiremix
list individual crates, while rav1e uses a bundle. The xtrs release has
ls-dos disabled, excluding both conditional files and their bindist rule.
No ebuild runs. The Libraries restriction check and HTTP denial handling
apply before further download attempts. This review covers only these
pinned configurations and does not establish redistribution rights.

The reference run staged all 26 CPVs below with 364 source rows. Of 357
distinct archives (271866161 bytes), 233 came from the source index under
other CPVs and 124 from distfiles.gentoo.org. All passed target Manifest
size, BLAKE2B and SHA512 checks, plus SHA256 for indexed candidates.
Cached bytes are rechecked. Remove corrupt cache entries before retrying.

Inspect report.json for staged, missing, partial or restricted CPVs. Only
complete sets enter sources.parquet and per-CPV directories with tree/,
build/distfiles/, recipe.json and sources.parquet. The exit code is nonzero
for incomplete coverage or invalid inputs. The reconstructed configurations
omit shared eclasses, profiles and capture overrides. Staging provides no
evidence of build or replay success.

## Recovered CPVs and row counts

- `app-emulation/dxvk-3.1.1` (2)
- `app-emulation/faudio-26.11` (1)
- `app-emulation/hercules-sdl-crypto-4.8.0` (1)
- `app-emulation/hercules-sdl-decnumber-4.8.0` (1)
- `app-emulation/hercules-sdl-softfloat-4.8.0` (1)
- `app-emulation/hercules-sdl-telnet-4.8.0` (1)
- `app-emulation/nemu-3.3.0-r1` (1)
- `app-emulation/open-vmdk-0.3.13` (1)
- `app-emulation/spice-protocol-0.14.5` (1)
- `app-emulation/virtiofsd-1.13.2` (117)
- `app-emulation/xtrs-4.9d_p20250819` (1)
- `dev-games/godot-4.8` (1)
- `dev-games/irrlicht-mt-1.9.0.13` (1)
- `dev-games/ogre-14.6.3` (2)
- `dev-games/physfs-3.2.0` (1)
- `media-sound/dbmeasure-0.0.20100217` (1)
- `media-sound/gmtp-1.3.11-r4` (1)
- `media-sound/jack-keyboard-2.7.2-r2` (1)
- `media-sound/pianobar-2022.04.01-r1` (1)
- `media-sound/qastools-1.4.0` (1)
- `media-sound/wiremix-0.11.0` (220)
- `media-video/aegisub-3.4.2-r1` (1)
- `media-video/mkclean-0.8.10-r1` (1)
- `media-video/rav1e-0.8.1` (2)
- `media-video/srs-6.0.195` (1)
- `media-video/videotrans-1.6.1-r2` (1)
