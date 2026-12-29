# NoDwarf retries for amd64

From the repository root use a fresh scratch directory, Python 3.12 with
pyarrow and zstandard, Docker and GNU readelf. Fetch the sibling tools by
exact branch, then extract only the pinned files into scratch.

```bash
set -euo pipefail
d=scripts/gentoo-corpus/debug
r=$d/retries/NoDwarf
w=$(mktemp -d)
git fetch origin refs/heads/codex/ready/corpus/Gentoo29{Source,Validate}
git show c177c31531f186333ab6e3cf74210fbf1e4e1ebb:$d/sources.py > "$w/sources.py"
git show e2ce5bdd09deaf49abec9f53256d8cef97f4952f:$d/validate.py > "$w/validate.py"
release=ccdc15369331c3f30017552b19ee2e2250848f6e
curl -qfsSL "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/$release/packages.parquet" -o "$w/packages.parquet"
python3 "$w/sources.py" --cache "$w/cache" --out "$w/stage" \
  app-portage/cpuid2cpuflags-18 dev-libs/maloc-1.5-r1 sci-libs/openlibm-0.8.7 \
  sys-apps/which-2.23 sys-process/time-1.10
python3 -B "$r/retry.py" "$w/stage" "$w/packages.parquet" "$w/plan"
docker pull buildpack-deps@sha256:7b33840603e93b1a5ce7bcca1ea536e8bfcc2c2916f176a361641678fb125e4a
python3 -B "$r/test_nodwarf.py" "$w/stage" "$w/packages.parquet" --validator "$w/validate.py"
```

Omit --validator for the offline generation test alone. Source pins
kheavey/gentoo-linker-corpus-sources at d816a027f196fc4fa25e17e3fa50815deac0e394.
The generator verifies the serialized recipes, tree files, archives and release
table. Keep plan/evidence.json outside Git. It records the original package
rows, complete dependency lists and hashes of the original dependencies
strings, source files and retry settings. All use Gentoo tree
57dec8dc002a965c647f8d7acd4ffb459e7a31fc, glibc 2.43-r7, GCC
16.2.1_p20260926 and binutils 2.47. Which has 304 recorded dependencies,
the others 305 each. Maloc uses readline 8.3_p6-r1 without mpi or doc.
Time has texinfo 7.3. OpenLibm has static-libs disabled.

## Coordinator

For each exact CPV, prepare a fresh disposable offline capture root with
the matching tree, dependency snapshot, staged distfile and release USE.
With ROOT pointing to that disposable root and package.env a directory,
install only the generated settings before the normal debug capture.

```bash
dest=${ROOT:?set disposable root}/etc/portage
install -D -m644 "$w/plan/package.env/zz-nodwarf" "$dest/package.env/zz-nodwarf"
for f in "$w"/plan/env/*.conf; do install -D -m644 "$f" "$dest/env/${f##*/}"; done
```

Check effective flags after profile and coordinator overrides. Preserve the
MAKEOPTS suffix during compile and install. Keep actual capture metadata
separate from the plan. Follow gentoo-debug/recovery-20261229-b/w001/part-01
at the release revision for recipes.json, producers.json and replay evidence.
Record the make overrides alongside the effective flags and retain the
original release LDFLAGS. Require positive direct counts, nonempty
.debug_info and every producer passing Validate, plus full shard validation
and byte-identical GNU ld replay before marking complete.

## Baseline and observed changes

Release used -O2 -pipe. The debug control used -O0 -g -pipe and release
LDFLAGS throughout. Missing information was visible before installation.
No strip workaround or additional source edits are used.

| Package | Control and retry |
| --- | --- |
| cpuid2cpuflags | Makefile.am links arm.o, ppc.o and hwcap.o even when CPUID_ARM and CPUID_PPC are absent. Their guarded bodies disappear. Add -g3 for macro DWARF in all three empty units. |
| which | getopt.c and getopt1.c define ELIDE_CODE for glibc >= 2 outside libc. Add -g3 to retain both units. |
| time | src/rusage-kb.c guards ptok with GETRUSAGE_RETURNS_PAGES, false on this host ABI. Add -g3. |
| maloc | src/aaa_lib has empty libmaloc_la_SOURCES. Libtool uses --whole-archive on four convenience archives, giving zero direct objects. Override BASE_LIBS, VSYS_LIBS, VSH_LIBS and PSH_LIBS to pass their .lo files directly. Same 16 PIC objects, glob order within groups can differ. Keep baseline flags. |
| openlibm | Make.inc:190 uses SFLAGS and filters out debug flags for 23 amd64 .S files. SFLAGS=-O0 -g -pipe yielded GNU AS 2.40 without recorded options, failing the producer rule. Set amd64_SRCS=fenv.c to let the upstream duplicate filter select the C implementations from src/Make.files. Keep baseline flags. This changes implementations and may change numerics. nm -D --defined-only showed all 321 original names plus nearbyintl from s_rintl.c. Treat this as a distinct build variant. |

The disposable Debian probes reproduce the relevant ebuild steps including
Maloc's three patches, Vio_getc append and autoreconf, and OpenLibm's two
sed edits. They use plain configure and make with GCC 12, without Portage
eclasses, installation, execution of built applications, link capture or
replay. The test streams expected build objects to Validate.dwarf without
extracting container output on the host. The coordinator must independently
check the actual captured link inputs.
