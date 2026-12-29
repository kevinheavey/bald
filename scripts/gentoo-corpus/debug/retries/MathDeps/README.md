# MathDeps offline linker retries

Use a disposable Linux amd64 Docker worker with Python 3.11+, PyArrow,
curl, tar and zstd. From the Bald root, stage anonymous public inputs once.
The source worker is read from its tested commit without merging its history.

```bash
set -euo pipefail
m=scripts/gentoo-corpus/debug/retries/MathDeps
w=$(mktemp -d)
echo "$w"
git fetch origin refs/heads/codex/ready/corpus/Gentoo29Source
git show c177c31531f186333ab6e3cf74210fbf1e4e1ebb:scripts/gentoo-corpus/debug/sources.py > "$w/sources.py"
cpvs=(sci-libs/btf-1.2.6 sci-libs/cgcode-1.0-r2 sci-libs/ldl-2.2.6-r1 sci-mathematics/calc-2.13.0.1)
python3 "$w/sources.py" --cache "$w/cache" --out "$w/stage" "${cpvs[@]}"
python3 "$m/retry.py" all "$w/stage" "$w" --fetch
url=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve
curl -qfsSL "$url/40f33a94d8b040ddd770db6f50aab95fea256127/data/pack-00004.tar" -o "$w/runtime.tar"
echo "10f973f39de98d2f0b75c40f7f8d33f9e47397b85a4cc92b59595853a8351e7b  $w/runtime.tar" | sha256sum -c -
tar xOf "$w/runtime.tar" 856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843.zst | zstd -dc --long=27 > "$w/base.tar"
```

Run the desired CPV in a fresh directory. No host mounts or package execution
on the host. The script imports the verified base, runs an isolated container
with networking disabled and removes its temporary image. Run serially.

```bash
python3 "$m/retry.py" all "$w/stage" "$w" --run "$w/results"
python3 "$m/check_mathdeps.py" "$w/results"
python3 -B "$m/test_mathdeps.py"
```

Each run prints the CPV and input tar digest. Keep build.log and raw.tar
outside Git. The latter contains raw ld-capture records/links and store,
including probes. Treat it as untrusted. Ignore partial output on failure.
check_mathdeps.py matches primary output hashes to the log, checks stored
input digests and screens direct package objects for a .debug_info marker.
These are candidate captures for coordinator review. The public example
`gentoo-debug/recovery-20261229-b/w001/part-01` requires filtering,
per-object DWARF producer checks, complete recipes and notices, byte-identical
GNU replay, indexed packs and checksums before publication.

## Evidence and differences

* Source release kheavey/gentoo-linker-corpus-sources at
  d816a027f196fc4fa25e17e3fa50815deac0e394, Gentoo tree
  57dec8dc002a965c647f8d7acd4ffb459e7a31fc. Each CPV has one
  configurations.parquet row with USE `abi_x86_64 amd64 elibc_glibc kernel_linux`.
  sources.json pins the staged Manifest, ebuild, patches, metadata and archive.
* kheavey/gentoo-linker-corpus at ccdc15369331c3f30017552b19ee2e2250848f6e.
  Join packages.parquet dependencies on exact CPV to runtime.parquet
  dependencies, then SHA-256 to objects.parquet. retry.py pins those byte
  ranges and raw hashes. build.sh verifies the actual shared libraries from
  invocations.parquet before use. The standalone base follows the example shard.
* BTF and LDL use sci-libs/suitesparseconfig-5.4.0 (release GPKG MD5
  58251476687caeacba9ee98760bbf0d8), satisfying LDL's <7 constraint.
  Both disable static installation and LDL disables docs. Release links
  fea8521226b8470287095995 and ed42f027ffece48058c506aa use two libtool
  convenience archives under --whole-archive, yielding zero direct package
  objects. Override only the final Automake LIBADD variable to pass the
  same long and int object lists in order, retaining SUITESPARSECONFIG_LIBS.
  No source or Makefile edits are needed.
* CGCODE uses the virtual/blas-3.8-r1 link interface from
  sci-libs/blas-lapack-aux-wrapper-6-r1 (befec4e0beea5bdac4423f398907cf92).
  Its blas.pc and libblas.so match the release. The wrapper exposes dummy
  symbols. This link-only retry omits the numerical backend packages
  flexiblas-3.5.0, lapack-3.12.1-r2 and openblas-0.3.34. Apply the Gentoo
  makefile patch, append make.inc as in the ebuild and explicitly set debug
  Fortran flags with argument mismatch compatibility.
* Calc has no successful release package (both linker attempts failed).
  Use the base sys-libs/readline-8.3_p6-r1 and sys-libs/ncurses-6.5_p20251220,
  dev-util/pkgconf-3.0.7 and virtual/pkgconfig-3. Apply both Gentoo patches
  and the custom library symlink. The empty EPREFIX edit is a no-op.
  A baseline debug build failed in func.c on old-style function pointers
  under GCC 16's C23 default. Use -std=gnu17, clear upstream -march=native
  via ARCH_CFLAGS and keep the serial make and ebuild library order.
* These are direct configure/make equivalents in /job, skipping Portage
  installation, autotools econf defaults and application tests. No extra
  source patches. Use -O0 -g -pipe instead of release -O2 -pipe for the
  three successful packages, preserve the release linker flags and route
  GCC through -B/job/bin/ to GNU ld.bfd instead of release LLD.
