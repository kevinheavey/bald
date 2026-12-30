# W33Arcade debug retries

Run from a complete Bald checkout on amd64 Linux. The tested setup used
Bash 5, Python 3.12, uv, curl, GNU tar, zstd and a disposable local Docker
28.4.0 daemon on `/var/run/docker.sock`. Use a private scratch directory
outside Git with one writer. Allow space for the 2.8 GiB cache, the Docker
image and guest, build logs, ELF files and capture stores.

```bash
set -euo pipefail
umask 077
d=scripts/gentoo-corpus/debug
r=$d/retries/W33Arcade
w=$(mktemp -d)
export UV_CACHE_DIR="$w/uv"
uv venv --python 3.12 "$w/venv"
uv pip install --python "$w/venv/bin/python" pyarrow==27.0.0 pyelftools==0.32 zstandard==0.25.0
export PATH="$w/venv/bin:$PATH"
python3 -B "$r/stage.py" "$w/cache" --fetch

# Offline from here. Each run needs a new output directory.
bash "$r/run.sh" "$w/cache" "$w/run"
W33ARCADE_RUN="$w/run" python3 -B "$r/test_w33arcade.py" -v
python3 -B "$d/producer_gate.py" --captures "$w/run/recaptured" > "$w/producers.json"
```

For one package, give the exact CPV before `--fetch` and after the run directory.
The integration tests expect all five packages. To inspect a plan
without Docker or recheck a saved capture separately, use

```bash
cpv=games-arcade/abe-1.1-r2
s=${cpv/\//__}
python3 -B "$r/stage.py" "$w/cache" "$cpv" --stage "$w/plan"
python3 -B "$r/verify.py" "$w/run/$s/retry.json" "$w/run/recaptured/$s"
```

## Inputs

The public pilot is `gentoo-debug/recovery-20261230/w001/part-01` in
`kheavey/gentoo-linker-corpus@74401795299e7be1654b8dd0f72a8b41ab0f639e`.
The GameDeps helpers pin its sums and the release indexes. The pilot pins
the base tar, filter, Gentoo snapshot
`57dec8dc002a965c647f8d7acd4ffb459e7a31fc`, build helpers, linker and capture
tools. The debug source stager verifies the exact USE configuration, ebuild,
patches and distfiles from
`kheavey/gentoo-linker-corpus-sources@d816a027f196fc4fa25e17e3fa50815deac0e394`.
The tree must agree with the source files and the Manifest DIST lines.

Each row in `providers` pins CPV, BINPKGMD5 and uncompressed gpkg SHA-256.
Match installed release dependencies to runtime rows across jobs by CPV,
USE and SHA-256. Fetch the corresponding compressed ranges from the object
index and check both hashes. Abe and Methane failed in the release and lack
their own runtime rows. Even identical CPV and USE can yield different
binaries, as with SDL_mixer for GNU Robbo versus Abe and GLtron.

`plans.sha256` locks the five sorted `retry.json` files, including provider
selection, source hashes and compiler settings. The 25 base pins include
the toolchain and indirect inputs such as ncurses, readline, bzip2, libffi,
PCRE2 and util-linux. Both fetch and offline staging check the plans.
Replace any corrupt cache entries before retrying. No credentials are needed.

## Builds and failed attempts

The runner filters and imports the verified base. It requires network mode
`none`, zero mounts and zero configured environment entries on each new
container. It copies the tree and seed before startup, collects the results
after exit and removes the container. The client uses an empty configuration.
The runner removes the imported image at the end.
An early preflight expected a PATH entry and stopped before building. The
imported image has an empty environment. An initial standalone replay copied
a directory into the existing `/corpus` one level too deep. The guest now
replays its own capture directly.

The amd64 23.0 profile uses GCC 16.2.1_p20260926, glibc 2.43-r7, GNU ld.bfd
2.47 and `-j4`. The guest installs the selected compile dependencies with
`--usepkgonly --nodeps`. For GLtron, Methane and Numpty Physics it extracts
X11 headers from xorg-proto-2025.1. Methane also needs the Vulkan and
vk_video headers from vulkan-headers-1.4.363.0. These two header packages
lack matching release binaries. Staging verifies the X.Org and Khronos
archives against both the SHA-256 pins and the Gentoo Manifest SHA-512.

The guest runs `ebuild clean compile` with `-O0 -g -pipe`. The pilot's
`-Wl,-O1` controls the linker. The initial offline attempts exposed these
package-specific failures.

* **GLtron** needed the OpenGL SDL variants, SMPEG and SDL_sound with mikmod
  and Vorbis. Regenerating configure from configure.in lost the ebuild's fix.
  gltron.o lacked DWARF and C++ ended in `-Os`. Preserve CFLAGS and remove
  that optimization block. A second attempt missed six Lua library members.
  Change the local assignment to AM_CFLAGS so Automake includes CFLAGS.
* **Abe** failed at Map.c:948. GCC 16's C23 default treats the empty
  parameter list of finishDrawMap as taking no arguments. Use `-std=gnu17`
  for C only.
* **Methane** failed at TinyClan/Core/IOData/file_help.cpp:91 with undeclared
  unlink. Add `-include unistd.h` to CXXFLAGS only and retain C++20.
* **GNU Robbo** linked with SDL_ttf but font.o had no debug unit. Its pixmap
  code is inactive. Unused-symbol and type retention alone failed. Append
  `-g3 -g` only to font.o for macro DWARF and a final literal `-g`.
* **Numpty Physics** passed direct-object inspection. The ebuild fixed Box2D,
  but five linked glaserl units ended in `-O2`. Remove that bundled makefile's
  extra `-g -O2` assignment.

Independent builds of GLtron and Numpty Physics produced identical ELFs
but different archive hashes. Only the member timestamps differed, including
nested archives. Those differences changed the corpus case IDs. Use
GNU ar's `D` modifier and `ranlib -D` for these two games. The verifier
rejects timestamped members and reports the case ID in `evidence.json`.

## Evidence

The capture hook records compile-phase `A` for the exact CPV. The verifier
checks every observation against the effective environment, source plan,
collected distfile list and guest distfile hashes. The links below passed
after the fixes.

| CPV | Effective A | gpkg | Direct objects | Local archive objects | Linked game units |
| --- | --- | ---: | ---: | ---: | ---: |
| games-action/gltron-0.70-r3 | gltron-0.70-source.tar.gz gltron.png | 25 | 1 | 93 | 88 |
| games-arcade/abe-1.1-r2 | abe-1.1.tar.gz abe.png | 13 | 15 | 0 | 15 |
| games-arcade/methane-3.0.2 | methane-3.0.2.tar.gz methane.png | 9 | 157 | 0 | 157 |
| games-puzzle/gnurobbo-0.68 | gnurobbo-0.68-source.tar.gz gnurobbo-0.68-single-variable-declarations.patch | 17 | 13 | 0 | 13 |
| games-puzzle/numptyphysics-0.3.8 | numptyphysics-0.3.8.tar.gz | 13 | 27 | 36 | 62 |

The guest selects one successful, named compile-phase BFD link per game.
It uses `replay.py` to restore the inputs in an empty chroot and copies in
the pinned GNU linker, loader and libraries. The original ELF, capture
and relink SHA-256 must agree. The verifier checks every input blob and
resolves providers against the pins and guest installed-package records.
The owner helper infers Portage and gcc-config for the two generated loader
configuration files. The verifier requires final `-O0` and literal `-g` in
each target object and linked game unit. GLtron's nested Lua archives also
appear as top-level link inputs and are counted once. Some archive members
are unused. Abe and GNU Robbo each pull in one prebuilt glibc `atexit.c`
unit at `-O2`. The verifier checks its directory, producer hash and
`libc_nonshared.a` hash separately.

These case IDs and ELF hashes were observed with deterministic archives.
Each retry compares the GNU ld replay with its own capture.

| Link output | Case ID | ELF SHA-256 |
| --- | --- | --- |
| gltron | `b15900ee180e1c0e18d75b73` | `512ab1ed7f5596e685a31890ce7ab63fe3dac5f54670aae2bbf1a7d3d0d06d6c` |
| abe | `b60e3f425cb0b2e0e37e560b` | `cd4fa578681d5bc88f2625443f2f663b4076c84a98a19847a6e45b49e0268c86` |
| methane | `67c14d59aac9fe8b16ac801f` | `4ead45515ecc265c135dc0c61f196d7c7ba9d98db179f3ecaba190e3b83776af` |
| gnurobbo | `2a899c404f0c5b96a0fb2ec2` | `78da00f99eb37a37327c0dfe22e8e0484f11526f3b9343d7ba2899b09bd07ab5` |
| numptyphysics | `47a83adcf3333e80ba346810` | `090848e39d849f8edd9327a11aafc500ac6a10b757bb6e7ffccdef7a3f5794eb` |

Keep `build.log`, `retry.json`, `evidence.json` and the corresponding
`recaptured` directory private. There is no game installation or execution,
runtime dependency validation, Bald replay, publication review or upload.
