# LegacyC debug retries

Run from the pinned Bald checkout on amd64 Linux with Bash, Python 3.12,
PyArrow, Git, GNU tar, curl, zstd and Docker. Use private scratch space.
Only the first command after setting the paths needs network access.

```bash
set -euo pipefail
worker=scripts/gentoo-corpus/debug/retries/LegacyC
scratch=$(mktemp -d)
bash "$worker/fetch.sh" "$scratch/in"
python3 -B "$worker/retry.py" "$scratch/in" "$scratch/plan"
python3 -B "$worker/retry.py" "$scratch/in" "$scratch/results" --mode compare
```

For one coordinator retry, with the same inputs and a new output path, run

```bash
python3 -B "$worker/retry.py" "$scratch/in" "$scratch/one" --mode gnu17 --cpv app-editors/shed-1.16
```

Repeat `--cpv` for a subset. Preparation writes inputs.json with each archive
URL, SHA-256, ebuild and patch hashes, release configuration and flag delta,
and seed/dependencies.json with the exact common VDB evidence. Compare runs
the unmodified debug compile first and then changes only the CFLAGS argument
in the public compile script. For cvoicecontrol it also runs the explicitly
patched accessor attempt described below. Each attempt starts a fresh network-disabled
container with no host mounts and runs the shard's configure and capture
scripts. The exit code reflects the last mode per CPV. Infrastructure and
integrity errors abort. Keep private logs and failed attempts out of shards.

Under each mode, inspect `category__package-version/status`, build.ns,
effective.json, records/links-bfd, records/installed.json and store. A failed
compile can lack postprocessing and leave probe links. Even a successful
compile needs target link review, DWARF checks, replay, licensing and metadata
review before inclusion. Use the generated gnu17.sh as build/compile.sh for
the seven language-only retries. Do not apply it to other packages.

## Evidence

* [Debug contract](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/ccdc15369331c3f30017552b19ee2e2250848f6e/gentoo-debug/recovery-20261229-b/w001/part-01)
  with release packages.parquet and data/pack-00004.tar at the same revision.
  All eight release rows have deps_exit 0, lld_exit and bfd_exit 1, build_ok
  false and blank CFLAGS and LDFLAGS. Use the shard baseline `-O0 -g -pipe`
  and leave the base linker flags alone. Verify all 304 installed CPVs,
  SLOT, USE, BUILD_TIME and BINPKGMD5 before compiling.
* [Source release](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394)
  via Gentoo29Source c177c31531f186333ab6e3cf74210fbf1e4e1ebb.
  packages.json pins the SHA-256 of each staged recipe.json. The Gentoo Git
  tree 57dec8dc002a965c647f8d7acd4ffb459e7a31fc has thin Manifests.
  Compare their DIST lines against the release full Manifests and record both
  hashes. Use the tree's ebuilds and existing Gentoo patches unchanged.
  The only additional source change is the accessor patch below.

## cvoicecontrol exception

The baseline fails on activateAllSamples. GNU17 fixes the prototype but
then ncurses_tools.c fails on an opaque WINDOW. The accessor mode embeds
cvoicecontrol-getcurx.patch in accessor.sh, logs it and installs it as a
Portage user patch only for this exact CPV. It replaces twelve reads of
win->_curx with getcurx(win). inputs.json records its SHA-256. The original
archive and ebuild remain unchanged. Use accessor.sh as build/compile.sh
for a separate cvoicecontrol capture. To reproduce only this attempt run

```bash
python3 -B "$worker/retry.py" "$scratch/in" "$scratch/voice" --mode accessor \
  --cpv media-sound/cvoicecontrol-0.9_alpha-r2
```

Use `--mode gnu17` for an unpatched retry. The compare mode includes both.

## Recheck the measurements

With pyelftools 0.33 and zstandard 0.26.0 installed, run

```bash
python3 -B "$worker/check_legacy_c.py" "$scratch/results"
```

results.json records a baseline diagnostic and counts of direct package
objects by selected link output. The check verifies the failed baseline,
successful retry, captured object digests and DWARF producer flags for those
links. It skips runtime startup objects, configure probes and other unlisted
outputs. Counts are per link and can include shared inputs. The auxiliary
links tap and zbogotest are build evidence only.

For libowfat the ebuild appends `-fomit-frame-pointer` to both languages.
The static archive itself has no ld step. Select the final `t` consuming
t.o and libowfat.a, skipping two same-name feature probes. The direct object
check covers t.o only. Upstream builds the ent generator with `-g` and the
compiler default dialect and requests `-O2` for a headers probe (trypoll).
Leave these helper commands out of the debug selection.
