# W35Wx offline debug retries

Run from the repository root on Linux x86-64 with Bash, GNU coreutils,
Python 3.12, curl, zstd and a local Docker Engine on a Unix socket.
Keep the cache, builds, raw records, binaries and logs in private scratch
outside Git. Allow roughly 2.4 GiB for the cache, plus Docker's image,
one writable guest at a time, and space for the staged jobs and captures.
The runner sets limits of 6 GiB and 512 processes per guest. The test
used Docker 28.4.0 with vfs.

## Local run

The initial setup and `--fetch` use public HTTPS. Use a fresh environment
without credentials. In a disposable shell, point uv's cache and managed
Python directory at scratch. Only PyArrow is needed by staging. The
independent audit of a completed run also uses pyelftools and zstandard.

```bash
set -euo pipefail
umask 077
r=$PWD/scripts/gentoo-corpus/debug/retries/W35Wx
w=$(mktemp -d)
echo "$w"
export UV_CACHE_DIR="$w/uv" UV_PYTHON_INSTALL_DIR="$w/python"
uv venv --python 3.12 "$w/venv"
source "$w/venv/bin/activate"
uv pip install pyarrow==27.0.0 pyelftools==0.33 zstandard==0.26.0
python3 -B "$r/stage.py" "$w/cache" --fetch
```

All subsequent commands work offline. Each output directory must be new.

```bash
python3 -B "$r/test_w35wx.py"
bash "$r/run.sh" "$w/cache" "$w/run"
W35WX_RUN="$w/run" python3 -B "$r/test_w35wx.py"
bash "$r/run.sh" "$w/cache" "$w/replay" --replay "$w/run/recaptured"
diff -r "$w/run/evidence" "$w/replay/evidence"
```

To stage just one job without Docker or to rebuild that job, use an exact
CPV. The same CPV list can precede `--fetch` or follow the `--replay` path.

```bash
cpv=app-text/xchm-1.37-r1
python3 -B "$r/stage.py" "$w/cache" "$cpv" --stage "$w/plan"
bash "$r/run.sh" "$w/cache" "$w/one" "$cpv"
```

Require a zero runner exit and `ok: true` in each `evidence/CATEGORY__PF.json`.
For each CPV inspect `CATEGORY__PF/{plan.json,recipe.json,build.log,build.exit}`
and `recaptured/CATEGORY__PF/{status,archives,effective.json,records,store,reference}`.
The exit file covers the entire guest script. The pilot's status covers
compilation. Replay-only mode rechecks the cache, reconstructs the plans
and reads the previous raw captures. It needs the retained reference bytes.
Run the optional batch audit on a complete five-job build directory.

## Inputs and builds

* The public `kheavey/gentoo-linker-corpus` revision is
  `74401795299e7be1654b8dd0f72a8b41ab0f639e`. The pilot is
  `gentoo-debug/recovery-20261230/w001/part-01`. Its pinned checksums and
  provenance cover the build helpers, GNU ld and the Gentoo tree from
  codeload.github.com at `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`.
  The SHA-256 of the base tar before filtering is
  `856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843`.
* `kheavey/gentoo-linker-corpus-sources` at
  `d816a027f196fc4fa25e17e3fa50815deac0e394` supplies the exact CPV/USE
  recipes and distfiles. Staging checks the ebuild, files, metadata and
  DIST lines of the thin tree Manifest against that release. The guest
  checks the actual distfile SHA-256s before and after compilation.
  The verifier checks compile-phase `A` and the saved effective value
  against all recipe basenames, allowing either order for the Sound of
  Sorting tarball and PNG.
* `packages.parquet` supplies the installed snapshot and package.use.
  Staging joins `runtime.parquet` and `objects.parquet` for the base and
  dependencies and rejects equal-USE substitutions. Other exact dependency
  objects supply GObject introspection, libglvnd, Boost for OpenYahtzee and
  SDL 1 for Sound of Sorting. The five plans share a pool of 49 corpus
  GPKGs. [binhost.sha256](binhost.sha256) pins the remaining 16 GPKGs
  under the public Gentoo amd64 23.0 x86-64 binhost.
  In particular, the corpus target binaries for shared-mime-info and
  gtk-update-icon-cache have different BINPKGMD5 values. The locked files
  match the required `ff50f79f4b14b8942529ca979dc5f673` and
  `08cb0cefe040f908c806a99f64ce46fc`, respectively.
* Staging checks each GPKG's SHA-256 and snapshot BINPKGMD5 before use.
  Verification compares the entire installed CPV set and every USE, SLOT,
  BUILD_TIME and BINPKGMD5 after compilation. The 304 base packages plus
  56–59 selected dependencies form a compile subset. Portage uses local
  binaries with dependency resolution disabled. Each plan lists the 26 or 27 unused
  entries from the release build root under `omitted`. Retain the verified
  cache because individual Gentoo binhost files may expire. A missing or
  mismatched object stops staging. A locally retained GPKG can be put
  at `$w/cache/<full SHA-256>` before retrying `--fetch`.
* The runner uses an empty Docker client config, imports the pinned filtered
  base, copies files with `docker cp`, and checks network mode `none` and
  zero mounts before starting each fresh guest. It removes its guests and
  image on exit. Never run `guest.sh` or `verify.py` on the host.
* The guest installs shared-mime-info 2.5.1, Cairo 1.18.4-r1 and Pango
  1.58.2 before GTK+ 3.24.52. It checks pkg-config, the MIME cache, and
  glib-utils 2.88.4's glib-genmarshal and glib-mkenums. The pinned roots
  lack intltool and itstool. Neither was required. wxGTK 3.2.8.1-r2 uses
  `3.2-gtk3/3.2` with X, lzma and spell. xCHM retains NLS.

## Evidence and boundaries

The target step is the pilot's `ebuild clean compile` on amd64 23.0 with
GCC 16.2.1 and GNU ld.bfd 2.47.0. No target installation, application
execution or runtime tests are performed. The original ebuilds, Gentoo
patches and upstream sources are unchanged. For wxHexEditor only, the
guest adjusts the pilot capture script to create the 256 hash directories
in each of hcache and store for the Portage user before compilation.
Root's two OpenMP checks otherwise create directories that the build user
cannot write to. The first capture lost 14 input hashes and was rejected.
The successful retry used a fresh guest.

[verify.py](verify.py) reuses [check_capture.py](../../check_capture.py)
and [replay.py](../../../replay.py). It checks effective CFLAGS and
CXXFLAGS of `-O0 -g -pipe`, plus the original OpenYahtzee ebuild's
`-std=c++11` suffix for C++. The upstream build also uses its synonym
`-std=c++0x`. The profile's `-Wl,-O1` is a linker option. Each direct
package object must be an x86-64 relocatable with readable DWARF compilation
units, literal `-g` and final `-O0`. The linked file must retain the
same number of compilation units per producer. System startup objects
and dependency libraries do not establish debug coverage. The batch
test independently parses the same objects with
[producer_gate.py](../../producer_gate.py).

A clean verification guest starts from the same checked base without the
build dependencies. For each eligible link it rechecks input sizes and
SHA-256, restores the captured inputs and symlinks to an empty directory,
checks the GCC plugin against the base and bundles the pinned BFD, loader
and libraries. The linker runs with the recorded arguments as uid/gid
65534 in a fresh chroot. This Docker route avoids the nested mounts of
the general checker. It requires zero exit, the expected ELF kind, size,
SHA-256 and direct byte equality against a retained copy from the builder.
Use only your own trusted, immutable captures. The verifier is specific to
these plain GCC links and rejects response files. The two OpenMP probes
and configure probes are excluded. The generic checker has different probe
and CXXFLAGS rules. A pass here establishes local recovery and replay only.
It provides no installation, ownership, licensing or publication approval.

## Observed local captures

The table gives the pre-install ELF, direct debug objects, byte count and
SHA-256 for an offline build. Compare BFD to its own capture. A new build
can have different timestamps, record names and hashes.

| Exact CPV | Output | Objects | Bytes | SHA-256 |
| --- | --- | ---: | ---: | --- |
| app-editors/wxhexeditor-0.24-r4 | wxHexEditor | 12 | 5966032 | `9213ff696b182d8a9ef4cc076b816e1b28e3527113528517b334f041d5ff22f6` |
| app-text/diff-pdf-0.5.1-r1 | diff-pdf | 3 | 1277632 | `309859eab001c17b35b5685f3aa45077fbfb26cacfd71ec250cc31b6e91f507b` |
| app-text/xchm-1.37-r1 | xchm | 13 | 4282880 | `9e0bc3e7c93f2d422ec893da09300685771293754ecdabc3f1f28cf015ed52fd` |
| games-board/openyahtzee-1.9.3-r3 | openyahtzee | 11 | 4003528 | `9c18c2862d1d60ddb53a4905bcf129e5dca3a25a7db745a3c69bdc9be31d83a4` |
| games-misc/sound-of-sorting-0.6.6_pre20221012-r1 | sound-of-sorting | 10 | 3742512 | `7eabb947eb5d46d530a0d1bd65366faa66b5589902629d5a3328d3fc56b745da` |
| games-misc/sound-of-sorting-0.6.6_pre20221012-r1 | sorting-test | 6 | 2506272 | `7734a195758af14612f9060eb6311da01e00afb7d0222b45cff7869d3af022b4` |

Observed compile-phase `A` values in package order were
`wxHexEditor-v0.24-src.tar.xz`, `diff-pdf-0.5.1.tar.gz`, `xchm-1.37.tar.gz`,
`openyahtzee-1.9.3.tar.xz` and
`sound-of-sorting-0.6.6_pre20221012.tar.gz sound-of-sorting_512.png`.

The first five names match shipped release outputs. `sorting-test` is a
`noinst_PROGRAMS` build-internal link. It shares five objects with
`sound-of-sorting`. The six links cover 50 distinct direct object hashes
and 55 object occurrences. The 18 excluded probes include an unsuccessful
OpenYahtzee configure check for `sqrt`. No probe counts as a recovered link.

A separate replay-only run reproduced the evidence files byte for byte.
On disposable copies the runner exited 1 and diagnosed the incomplete
wxHexEditor capture, a changed byte of the diff-pdf reference, a wrong
glib-utils BINPKGMD5, an extra `-O2` in OpenYahtzee CXXFLAGS and the
missing Sound of Sorting PNG in both saved observations of `A`.
