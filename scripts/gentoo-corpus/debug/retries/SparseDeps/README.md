# SparseDeps offline retries

Run from this directory on Linux x86-64 with Python 3.11+, PyArrow, curl,
zstd and a local Docker daemon. Use a private scratch directory outside Git
with room for the runtime, Docker layers and raw records. Use a fresh output
name on every invocation.

```sh
work=$(mktemp -d)
python3 -B stage.py "$work/cache" "$work/preview"
bash retry.sh "$work/cache" "$work/all"
bash retry.sh "$work/cache" "$work/one" sci-libs/klu-1.3.9-r2
python3 -B test_sparse_deps.py
```

Only staging downloads files. The preview and the retry's independently
restaged seed contain plan.json with exact CPVs, USE, archive and ebuild
hashes, dependency inventories and overlay SHA-256s. Remove any corrupt cache
entry before restaging online. Keep all outputs private.

The corpus revision 74401795299e7be1654b8dd0f72a8b41ab0f639e supplies
packages, runtime and object indexes. The recovery-20261230/w001/part-01
pilot pins the base, Gentoo tree and build scripts. The matching local
collector and linker wrapper are hash checked. The debug sources worker
verifies the d816a027f196fc4fa25e17e3fa50815deac0e394 release indexes
and distfiles. Each target uses the release configuration's archive list.
The retry imports the filtered base, copies the tree and seed into a
network-disabled container and runs the pilot's configure and capture steps.
No host paths are mounted. The default order builds KLU first and introduces
the binary CHOLMOD overlay only for SPQR and UMFPACK. Overlays accumulate
within a run. Use one CPV per invocation for a clean base each time.

As in the public runtime-root tool, dependency images are unpacked without
registering them in Portage. Use plan.json for their provenance. Installed
owner records alone will miss those files. The BLAS/LAPACK wrapper supplies
link inputs. FlexiBLAS, OpenBLAS and LAPACK backend packages are recorded in
the release inventories and absent from these overlays. This is a compile
retry and does not establish runtime functionality or publication eligibility.

## Build choices

* KLU uses suitesparseconfig-5.4.0, amd-2.4.6-r1, colamd-2.9.6 and
  btf-1.2.6. CHOLMOD shares the first three, adding camd-2.4.6-r1,
  ccolamd-2.9.6, gklib-5.1.1_p20230327-r1 and metis-5.2.1-r2.
  SPQR and UMFPACK also take the release cholmod-3.0.14-r1 image.
* All except KLU use blas-lapack-aux-wrapper-6-r1. Expose its existing
  versioned libblas.so.3 and liblapack.so.3 in /usr/lib64 for indirect
  resolution through libcholmod.so. The unversioned development links
  alone failed the SPQR and UMFPACK configure probes.
* CSDP's old-style declarations fail with GCC 16's C23 default. Override
  make's CC for this compile phase only to request GNU17. Keep the pilot
  debug flags and the ebuild's OpenMP settings.
* For local static archives passed under --whole-archive in the compile
  phase, direct.py expands every object in archive order before invoking
  the unmodified capture shim. Ordinary archive searches remain unchanged.
  This changes linker arguments and may change output bytes. The original
  KLU and CHOLMOD builds compiled but exposed no direct debug objects.
* A zero retry exit requires all requested builds and their checks to
  pass. Check each build.log and corpus/sparse.json under the PF directory.
  The latter records the effective compile-phase A list, USE, flags,
  exclusions, selected GNU ld links and DWARF producers by object digest.
  The checks reuse check_capture.py's metadata, link classification and
  direct-input checks inside the container. Run a separate reference
  replay and owner and license review before considering any publication.

For CSDP the evidence check requires the ebuild's exact extra defines,
include path and OpenMP flags. It excludes the pretend and setup
test-tc-openmp probes. The retry inserts one mkdir before the pilot compile
step to create sticky writable store and hash cache buckets. Otherwise the
root probes can prevent the build user from recording later inputs.

SPQR's spqr_parallel.cpp has no definitions without TBB. UMFPACK's
umfpack_global.c is empty and umf_dump.c disables its routines by default.
The make fragments append -g3 to these six object builds only, retaining
-O0. This supplies compilation units for producer inspection without
enabling TBB or changing package behaviour.
