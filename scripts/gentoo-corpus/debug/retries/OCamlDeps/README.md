# Offline OCaml debug retries

Use an isolated amd64 Linux Docker worker, Python 3.12+, curl, GNU readelf and
zstd. Keep the cache private, with one writer. From the Bald checkout run

```bash
set -euo pipefail
m=scripts/gentoo-corpus/debug/retries/OCamlDeps
w=$(mktemp -d)
python3 -B "$m/test_ocamldeps.py"
python3 -B "$m/retry.py" "$w/cache" --fetch
# Offline from here. Use a new output directory each time.
bash "$m/run.sh" "$w/cache" "$w/run"
```

Append exact CPVs to run.sh for a subset. To stage without building use
`python3 -B "$m/retry.py" "$w/cache" dev-ml/num-1.6-r1 --stage "$w/plan"`.
The runner rechecks SHA-256s, imports the pilot-filtered base and creates
a new network-disabled container per CPV. Inputs enter via docker cp.
No host bind mounts, package execution on the host or registry pulls are
needed. Keep results outside Git. Each results/dev-ml__PF contains build.log,
and on success raw.tar (untrusted /corpus), then evidence.json. A screening
failure returns nonzero. Zero candidates is a valid screening result.

## Reconstructing the dependency selection

The lock uses kheavey/gentoo-linker-corpus at
74401795299e7be1654b8dd0f72a8b41ab0f639e and the
gentoo-debug/recovery-20261230/w001/part-01 checksums and provenance.
The pinned tree archive provides ebuilds, patches, eclasses and profile.
Sources come from kheavey/gentoo-linker-corpus-sources at
d816a027f196fc4fa25e17e3fa50815deac0e394. To independently check the
lock after fetching, use Python with PyArrow and public network access.

```bash
mapfile -t targets < "$m/packages"
python3 "$m/../../sources.py" --cache "$w/source-cache" --out "$w/sources" "${targets[@]}"
python3 -B "$m/audit.py" "$w/cache" "$w/sources"
```

Subtract the 304 CPVs in base.tar's VDB and the target itself from each
packages.parquet dependencies list. Preserve every remaining CPV and USE.
Search runtime.parquet dependencies across all packages for the same
CPV and USE. This recovers original GSL and libpcre, checked against
BINPKGMD5 too. For the 13 missing tools and libraries, join the CPV
to runtime.parquet target_binpkgs. Resolve both via objects.parquet
by SHA-256. The latter 13 GPKGs are same-version rebuilds. Their bytes differ from
the original installed build dependencies identified by build_md5.
Do not claim original binary identity. The guest unpacks image and metadata
into the base and VDB, records actual MD5s, checks category, PF and USE and
runs ldconfig. This skips merge hooks. No dependency resolver or live tree
is involved. Only targets whose release requires ocamlbuild or stdlib-shims
receive those GPKGs.

## Capture interpretation

Use the pilot configure, compile, capture, collect and ld-capture scripts
unchanged, including amd64 23.0, -j4 and GNU ld.bfd 2.47. OCaml 4.14.2
embeds -O2 in its C compiler settings. Baseline num and camlpdf compiled
with the expected Portage flags but lacked direct C object DWARF. For num,
camlpdf, gsl-ocaml, mmap and pcre-ocaml the compile phase prepends a GCC
wrapper appending -O0 -g -pipe to the cross-prefixed driver (cc for camlpdf). No source
edits. OCaml native code can still lack compiler DWARF.

evidence.py compares the compile-phase A list and effective.json to the
locked distfile, USE and flags. It reuses debug/check_capture.py for
classification, input checks and direct ELF object DWARF producers.
Inspect links[].excluded and objects for reasons and producer strings.
For example the num retry qualifies dllnums.so (bng.o and nat_stubs.o)
and excludes nums.cmxs. Candidates still need GNU byte replay, package
output review, source and notice checks, and packing before publication.
This workflow stops at screening. It does not run application tests.
