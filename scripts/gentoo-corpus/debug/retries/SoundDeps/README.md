# SoundDeps debug retries

Use a private scratch directory outside Git on amd64 Linux with Python 3.12,
curl, zstd, GNU tar, ar and readelf, and a disposable Docker daemon. Run from
the Bald root. Give the cache one writer. Only the first two scripts fetch.

```bash
set -euo pipefail
s=scripts/gentoo-corpus/debug/retries/SoundDeps
w=$(mktemp -d)
python3 "$s/retry.py" "$w" --fetch
bash "$s/base.sh" "$w"
python3 "$s/retry.py" "$w" --stage "$w/plan"
bash "$s/run.sh" "$w" "$w/run"
```

Use fresh output paths. Optionally append exact CPVs from inputs.json to
run.sh or put them after the cache path before --fetch or --stage.
Staging alone verifies inputs without starting Docker. run.sh repeats
staging, imports the pilot-filtered base and uses docker cp into a fresh
networkless guest per CPV. It uses an empty Docker CLI configuration,
no bind mounts, and no package commands on the host. The guest indexes
only the selected local GPKGs and installs exact atoms with dependency
resolution disabled. The pilot runs ebuild clean compile and captures
GNU ld.bfd invocations. No target installation or application tests.

Inspect run/recaptured/category__PF for build.log, retry.json, raw/ and
evidence.json. Treat all captures as untrusted. Keep them out of Git.
A failed guest or evidence check makes the run fail. Screen again with
`python3 "$s/verify.py" "$w"/run/recaptured/*`. This checks the compile
A list, effective flags and USE, installed binary MD5 and USE, primary
link output digest presence, and SHA-256 plus DWARF producers of direct
package objects and regular package archive members. It does not establish replay,
notice clearance or publication eligibility.

## Reconstructing the lock

The release indexes select exact build variants. Runtime dependencies
supply SHA-256s, objects supply compressed ranges, and the downloaded
bytes must also match the target build's BINPKGMD5. JACK has no runtime
row. Use the media libraries, codecs and Berkeley DB from its build
list, requiring unique matching CPV and USE across runtime rows on
the same base. This shares seven packages with jack_capture and DB
with MOC. Only jack_capture takes jack2. FFTW and SDL2 are separate
requirements for Freeverb3 and SMPEG2.

With PyArrow installed, regenerate from anonymous pinned indexes.

```bash
mkdir "$w/src"
for f in packages objects runtime; do
    curl -qfsSL "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e/$f.parquet" -o "$w/$f.parquet"
done
for f in configurations sources; do
    curl -qfsSL "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394/$f.parquet" -o "$w/src/$f.parquet"
done
python3 "$s/lock.py" "$w" | diff -u "$s/inputs.json" -
python3 -B "$s/test_sounddeps.py"
```

The pinned recovery-20261230/w001/part-01 pilot supplies the base hash,
tree and capture scripts. The tree archive authenticates patches and
Manifests. The source indexes independently pin ebuild and distfile
hashes. For ncmpcpp retain the release Boost ICU package.use. Its
build-only dev-build/boost-m4-0.4_p20250404 has no matching runtime
binary. Stage the exact upstream commit from the ebuild and copy its
single build macro in the guest. The archive SHA-256 in retry.py was
checked against the tree Manifest's SHA-512. No documentation is installed.

## Scope of the evidence

* Freeverb3 links seven whole archives. Its primary link has no direct
  package .o inputs. The verifier checks each of 131 archive members
  separately with ar and readelf. A direct-object-only admission policy
  would still exclude it.
* SMPEG2 retains MMX. The two .S objects mmxflags_asm.o and mmxidct_asm.o
  are identical 624-byte ELF files with zero-sized text, data and bss.
  They have no DWARF. The verifier reports these separately only for
  the observed CPV, names and SHA-256. The other 26 direct inputs have
  debug producers. Strict all-input DWARF admission remains unresolved.
* JACK is a patched retry. The release build had failed. The unmodified
  debug build reached tools/evmon.c and GCC 16 rejected the three-argument
  callback. The local Portage user patch supplies the fourth argument.
  The upstream simd.lo rule replaces CFLAGS with -O and ISA flags.
  A compile-only MAKEFILES fragment retains the ISA flags with -O0 -g
  -pipe. This exposes impossible matching constraints at -O0. The patch
  uses memory inputs for the same four locations already named as memory
  outputs. Preserve jack-debug.patch with any recipe. No runtime or
  behavioral equivalence test was performed.
* ncmpcpp compiled with the release features and the pilot flags. Of
  52 direct inputs, 46 have -O0 -g producers. The six disabled-feature
  objects listed in EMPTY_CPP have zero-sized text, data and bss and no
  producer. As for SMPEG2, only exact name and SHA-256 matches qualify.
  Read without_producer in evidence.json before selecting any candidates.
  A successful screen with a nonempty list is partial DWARF evidence.
