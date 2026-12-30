# W35Puzzle offline debug retries

These five Linux x86-64 retries stop at `ebuild clean compile`. Each game
and each verifier gets a new disposable Gentoo container. Only the four
GNOME builds share the two helper packages from a separate bootstrap.
No game, test executable or benchmark generator is run.

## Local run

From the Bald repository root, use Python 3.12 with PyArrow 27, Bash,
GNU tar, curl, zstd and a local Linux amd64 Docker daemon accessible at
`/var/run/docker.sock`. The host needs room for a private cache (about
2.8 GiB at peak during fetch), seeds, captures and Docker layers.
Allow at least 15 GiB free with the
Docker vfs driver. Each guest has a 6 GiB memory limit and uses four
build jobs. Use an empty private scratch directory outside Git.

```bash
set -eu
umask 077
d=scripts/gentoo-corpus/debug/retries/W35Puzzle
w=$(mktemp -d)
echo "$w"
python3 -B "$d/test_w35puzzle.py"

# The only online step. No Hugging Face account or access token is needed.
python3 -B "$d/stage.py" "$w/cache" --fetch

# Disconnect here. Staging always verifies the cache again.
bash "$d/run.sh" "$w/cache" "$w/all"
python3 -B "$d/test_w35puzzle.py" --run "$w/all"

# Repeat verification only, including all link replays in new containers.
bash "$d/run.sh" --replay "$w/all/recaptured" "$w/cache" "$w/recheck"
```

For a subset, append distinct exact CPVs to either run command. With
`stage.py`, put them after the cache and before `--fetch` or `--stage`.
The `--run` test above audits a full five-game build. For example,
to build just Gweled and to inspect its staging independently, run

```bash
cpv=games-puzzle/gweled-0.9.1-r3
python3 -B "$d/stage.py" "$w/cache" "$cpv" --stage "$w/inspect"
bash "$d/run.sh" "$w/cache" "$w/one" "$cpv"
```

Use a new output path each time. The cache is reusable with one writer.
Retry an interrupted fetch with the same command. A checksum mismatch
stops the run. Retain the verified cache privately because Gentoo rotates
its binhost and distfiles. A missing historical package requires the
exact cached bytes under its SHA-256 name. No newer CPV is substituted.

The runner uses an empty Docker client configuration, imports the
pilot-filtered base locally, disables pulls and networking, checks for
zero mounts and an unprivileged container, and uses `docker cp` for
transfers. `logs/isolation.log` records the network mode, mount count
and privileged flag. The runner removes each container and the temporary
image on exit.
Only use these scripts with the pinned inputs and your own private
captures. Do not run `guest.sh` or `verify.py` on the host.

## Inputs and build decisions

* The public `kheavey/gentoo-linker-corpus` revision is
  `74401795299e7be1654b8dd0f72a8b41ab0f639e`. Use
  `gentoo-debug/recovery-20261230/w001/part-01` for the pilot scripts,
  base digest, capture shim digests and Gentoo tree
  `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`. The base, compiler,
  profile and GNU BFD 2.47 are the pilot versions.
* `sources.py` checks the exact CPV and enabled USE against
  `kheavey/gentoo-linker-corpus-sources` at
  `d816a027f196fc4fa25e17e3fa50815deac0e394`. Match the recipe files
  and DIST lines of the thin Git Manifest. Compare the compile-phase
  `A` in both capture files and the guest's distfile SHA-256 to the
  source record. The game sources and ebuilds are unchanged.
* Each plan checks all 304 base VDB records against that game's installed
  snapshot in `packages.parquet`. Resolve the runtime dependencies from
  `runtime.parquet` and join by hash to `objects.parquet`. Four-in-a-Row
  and Taquin also need the Vala API of librsvg 2.62.4. Take the Robots
  object after checking its identity against each game's own snapshot.
  `binhost.lock` adds build dependencies by CPV, SHA-256 and Gentoo
  23.0/x86-64 path. Across all five, 42 distinct GPKGs come from the
  pinned corpus and 16 from the public Gentoo binhost. Check SHA-256,
  snapshot BINPKGMD5 and internal CPV, SLOT, USE and BUILD_TIME, then
  compare the actual installed VDB to the plan.
* The original binary hashes for Cython 3.3.1 and lxml 6.1.3 were
  unavailable. The release target GPKGs have different MD5s and build
  times. Bootstrap these two build tools offline at the pinned CPV,
  SLOT and USE with Python 3.14 and lxml threads. Cython comes from a
  locked Gentoo distfile checked against the tree Manifest. lxml comes
  from the pinned source dataset. Both use the base's normal flags.
  Their new MD5s and build times appear separately in `rebuilt_helpers`.
  Gweled needs neither helper.
* Portage installs a compile subset with `--usepkgonly --nodeps`.
  Install Cairo 1.18.4-r1 and Pango 1.58.2, then shared-mime-info 2.5.1
  and the graphics loaders. Require all three pkg-config entries and a
  nonempty MIME cache before installing GTK+ 3.24.52 for GNOME or
  GTK+ 2.24.33-r4 for Gweled. Check glib-utils 2.88.4, intltool
  0.51.0-r3 and Perl XML::Parser, plus itstool 2.0.7_p20250326 and
  Vala 0.56.19 for GNOME.
* The pilot sets `-O0 -g -pipe`. The pinned Vala eclass also adds
  `-Wno-incompatible-pointer-types` to CFLAGS. Gweled's unoptimized
  `sge_core.o` references `rint` and the original link fails with a
  missing libm. Export `LIBS=-lm` only during Gweled's configure phase
  so libm follows the objects. The pilot LDFLAGS are unchanged.

## Observed build and replay evidence

| Exact CPV | Compile A | Game objects | Auxiliary objects | Game bytes | Game SHA-256 prefix |
|---|---|---:|---:|---:|---|
| games-arcade/gnome-robots-40.0 | gnome-robots-40.0.tar.xz | 23 | 0 | 762896 | `54b94b35ed7a2811` |
| games-board/four-in-a-row-3.38.1-r1 | four-in-a-row-3.38.1.tar.xz | 13 | 3 | 636608 | `97eb8db70505a414` |
| games-board/iagno-3.38.1-r1 | iagno-3.38.1.tar.xz | 23 | 5 + 5 | 12038704 | `426f0341315e895c` |
| games-puzzle/gnome-taquin-3.38.1-r1 | gnome-taquin-3.38.1.tar.xz | 19 | 2 | 1324304 | `f45af054e601bd41` |
| games-puzzle/gweled-0.9.1-r3 | gweled-0.9.1.tar.gz | 12 | 0 | 301768 | `66634f623acdb77a` |

All five games and four auxiliary links matched their captured output
bytes. The auxiliary links are `four-in-a-row-tests`, `iagno-tests`,
`iagno-perfs-tests-generator` and `taquin_tests`. The verifier excluded
34 configure probes. The 90 direct game objects and 15 auxiliary objects
had nonempty DWARF and producers showing `-O0` and `-g`.

The verifier uses the shared capture checks and restoration code. It
rehashes the stored inputs, checks the pinned BFD and GCC plugin and
restores each compile link into its own empty root in a fresh verifier
guest. It runs the linker with the original arguments as UID/GID 65534
after chroot, with the reference loader and libraries copied in. This
avoids bind mounts. Every output must match the saved non-executable
reference bytes, recorded digest, size and ELF type. These hashes identify
one capture. Independent compilations may differ.

Keep `seeds/*/retry.json`, `logs/`, `recaptured/`, the rebuilt GPKGs
and `evidence/*.json` private and out of Git. The reports distinguish
game links from auxiliary links and include object producers, case IDs,
record hashes and replay results. A failed package or verifier makes the
runner fail. Inspect its log and stderr before retrying.

This verifies compile and BFD replay only. It does not recreate every
incidental release package, install targets, test gameplay, inspect debug
info in system libraries, run Bald comparisons or complete ownership,
license and publication review. No artifacts are uploaded.
