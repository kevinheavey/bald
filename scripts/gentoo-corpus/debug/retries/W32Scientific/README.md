# Scientific debug retries

From the repository root on Linux amd64 with Docker, Python 3.11+, PyArrow
(tested with 22.0.0), curl, GNU tar and zstd, stage public inputs in scratch.
Use an empty Docker client config to avoid inheriting proxy settings.

```bash
set -euo pipefail
d=scripts/gentoo-corpus/debug
m=$d/retries/W32Scientific
w=$(mktemp -d)
echo "$w"
export DOCKER_CONFIG="$w/docker"
mkdir "$DOCKER_CONFIG"
mapfile -t cpvs < <(python3 -c 'import json,sys; print(*json.load(open(sys.argv[1])), sep="\n")' "$m/lock.json")
python3 "$d/sources.py" --cache "$w/cache" --out "$w/stage" "${cpvs[@]}"
python3 "$m/retry.py" "$w" all --fetch
url=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
curl -qfsSL "$url/data/pack-00004.tar" -o "$w/runtime.tar"
echo "10f973f39de98d2f0b75c40f7f8d33f9e47397b85a4cc92b59595853a8351e7b  $w/runtime.tar" | sha256sum -c -
tar xOf "$w/runtime.tar" 856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843.zst | zstd -dc --long=27 > "$w/base.tar"
```

Run offline with a new results directory. Replace `all` with one exact CPV
to retry separately. Budget space for Docker's image copies, especially on vfs.

```bash
python3 -B "$m/test_scientific.py"
python3 "$m/retry.py" "$w" all --run "$w/results"
```

Each job receives a tar stream over stdin, with no mounts or network.
The runner rechecks the base and each payload input, records exit codes
on stdout and keeps build.log and raw.tar outside Git. Treat raw output
as untrusted. Discard partial runs. The tar contains GNU BFD link records
and their store, including probes. No application smoke tests, package
tests, replay, publication or license review. These focused target builds still require
filtering, replay and packaging before inclusion in a debug shard.

## Pins and scope

The reference is kheavey/gentoo-linker-corpus at the URL revision above,
`gentoo-debug/recovery-20261230/w001/part-01/provenance.json`. Its base
and ld-capture.py match the release base and this checkout. lock.json
binds each staged recipe from kheavey/gentoo-linker-corpus-sources
`d816a027f196fc4fa25e17e3fa50815deac0e394`, including patches and ebuild.
The runner matches the selected non-test USE row to its one archive,
checks its SHA-256 and passes that exact A to tar. This is direct
configure/make evidence. It does not query Portage's environment.

Dependency tuples give objects.parquet pack, byte offset, stored length
and decompressed GPKG SHA-256. They come from runtime.parquet dependencies
or target_binpkgs for the selected versions in packages.parquet. Two
missing source configurations required mirror downloads. SuperLU 7.0.1
and Guile-Lib 0.2.7 (Gentoo r100) match the SHA-512 values in their
Gentoo Manifests at `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`.
retry.py pins both by SHA-256. No package manager installs on the host.

## Evidence and retry decisions

Run `python3 -B "$m/check_scientific.py" "$w/results"` after a complete
run, or append one CPV to check it individually. The checker matches each
native target digest to a successful GNU BFD record and checks A against
the log. In the container, verify.py reads DWARF units in the linked
programs or Punc package objects and rejects missing producers or final settings other than -O0 -g.
This does not prove that every linker input has DWARF. Keep the capture
for separate input inspection and replay. No application was launched.

* **Gcal** failed in the release. With all four Gentoo patches, autoreconf,
  GNU C17, _GNU_SOURCE, ncurses, NLS and libunistring, all four src programs
  linked. The recorded producer was GCC 16.2.1 20260926 with -g -O0.
  The base supplies libunistring-1.4.2, ncurses-6.5_p20251220 and
  gettext-0.23.2. The retry does not establish which setting fixed release.
* **Skribilo** initially stopped at the missing convert path. Adding the
  release ImageMagick and Ghostscript packages satisfied configure.
  Only their paths are needed for this target. Guile 3.0.11-r1 compiled
  the src/guile modules (77 compile-file commands) with Guile-Reader and
  Guile-Lib. No manual generation or application invocation. The .go files
  are Guile bytecode. Native -O0 -g is inapplicable and configure probes
  must be excluded.
* **GHDL** uses the Ada-enabled GCC 15.3.0 slot and mcode, without LLVM.
  The initial attempt was stopped when Ada commands appended -O after
  OPT_FLAGS. Pass ADA_FLAGS to configure too. Restrict make to default_paths.ads
  and ghdl_mcode because the default graph invokes the new compiler.
  The retry verified Ada and C producers and matched the mcode BFD record
  (419 inputs).
* **Punc** uses the Gentoo prepare steps and external numerical dependencies.
  The first attempt missed UMFPACK and tried to enter the removed bundled
  directory. The wrapper's versioned BLAS and LAPACK libraries live outside
  the default search path. Check the configure result explicitly. Use
  the wrapper only for linking, with no numerical backend or MPI. Pass
  convenience library objects directly for libpunc and libvf2c. Skip tools,
  documentation and PMG (pmgforce is off). The next linked-output check
  found GCC 15 -O2 in libvf2c. The retry identified atexit.c from the
  runtime. Keep unused debug types and symbols and verify each direct
  package object separately. All 154 showed GCC 16 -g -O0, and both
  libpunc.so.1.0.0 and libvf2c.so.1.0.0 matched their BFD records.
  The entire libvf2c DSO therefore has mixed optimization levels.
* **Reduze** failed in the release. Use CMake 4.3.6 with policy minimum 3.5,
  GNU C++14, the two Gentoo patches, bundled YAML, hash tables, GiNaC and
  CLN. No MPI, Berkeley DB, examples or docs. The first attempt was stopped
  after observing trailing -O2. Replace the two subdirectory overrides.
  A subsequent compile failed the libstdc++ comparator assertion in int.h.
  Fixing CompareNoPreferred exposed the same failure in propagator_is_less.
  The retry adds const to the call operators of both comparators and the
  analogous dia_is_less_by_name. Their comparison logic is unchanged.
