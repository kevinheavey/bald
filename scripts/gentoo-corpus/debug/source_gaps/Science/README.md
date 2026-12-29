# Recover Science sources

Run from the repository root with Python 3.11+, PyArrow and curl. Use a trusted
cache and a fresh output directory outside Git.

```sh
d=scripts/gentoo-corpus/debug/source_gaps/Science
python3 -B "$d/test_science.py"
python3 -B "$d/resolve.py" --cache /tmp/scidata --out /tmp/science-stage
```

Start with distinct root invocation CPVs from kheavey/gentoo-linker-corpus
at 74401795299e7be1654b8dd0f72a8b41ab0f639e. Subtract successful builds
(build_ok with positive cases) from all 399 debug package tables, then
exact CPVs from kheavey/gentoo-linker-corpus-sources at
d816a027f196fc4fa25e17e3fa50815deac0e394.

| Category | Release | Debug | Additional exact | Gap | Staged | Rows |
|---|---:|---:|---:|---:|---:|---:|
| sci-mathematics | 88 | 32 | 35 | 21 | 21 | 24 |
| sci-ml | 20 | 6 | 3 | 11 | 11 | 12 |

The input hashes bind the reviewed SRC_URI names to release USE and Gentoo
57dec8dc002a965c647f8d7acd4ffb459e7a31fc. Most use the revision-free
package name and version plus .tar.gz. Exceptions include two Dataplot
inputs, Debian and Fedora patches for nauty, the PyTorch tarball for
caffe2 and the bundled crates for safetensors. CUDA, ROCm and test are off.
Recheck these choices before changing any pin.

The Libraries helper screens release and recipe restrictions, stops on
HTTP 401/403/451 and verifies size, BLAKE2B and SHA-512 against the target
Manifest. Shared indexed files also require the indexed SHA-256. Only
public HTTPS downloads are used. No shell evaluation or distfile unpacking
is involved. This static review does not determine redistribution rights.

Only complete sets get per-CPV tree, build/distfiles, recipe.json and
sources.parquet. The aggregate sources.parquet uses the six columns and
bare filenames of gentoo-debug/recovery-20261230/w001/part-01.
The reconstructed configuration records release USE and local filenames.
Shared eclasses, profiles and build overrides remain external. These rows
do not establish debug build success.

Exit zero means all staged. Inspect report.json for restricted, missing
(no verified files) or partial results. Input integrity failures abort
the run. Use a clean cache if cached bytes fail verification.
