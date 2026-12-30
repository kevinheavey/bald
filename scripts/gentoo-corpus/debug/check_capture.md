# Check one debug capture before packaging

Run from the repository root on Linux with a trusted checkout, a trusted
absolute PATH and an immutable, completed capture. Use a merged-/usr system
with /usr/bin/python3 (3.10+), GNU readelf, zstd, patchelf, util-linux
unshare, and bubblewrap supporting nested unprivileged user namespaces.
Allow enough memory for tmpfs copies of the decompressed inputs and replay.
No Python packages, network access or other debug workers are required.

Use the **trusted reference base** from the README in
[kheavey/gentoo-linker-corpus, w001/part-01](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/ccdc15369331c3f30017552b19ee2e2250848f6e/gentoo-debug/recovery-20261229-b/w001/part-01).
Verify the tar SHA-256
`856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843`
before extraction. Keep the base separate from package builds. The checker
verifies ld.bfd 2.47 against provenance.json and trusts the base's other
tools and libraries. The shard pins release sources
`kheavey/gentoo-linker-corpus-sources@d816a027f196fc4fa25e17e3fa50815deac0e394`.
Source retrieval and license checks belong to packaging.

```sh
python3 -I scripts/gentoo-corpus/debug/check_capture.py \
  --corpus /captures/letterize/corpus --cpv app-text/letterize-1.4 \
  --base /verified/base > letterize.verdict.json
```

Supply the directory containing `status` (0), `effective.json`,
`records/installed.json` (collect.py target), `records/links-bfd/*.json`
(raw ld-capture.py records) and `store/HH/SHA256.zst`. The capture must
stay fixed until packaging. The checker takes no flags from shell scripts.
CFLAGS and CXXFLAGS each default to `-O0 -g -pipe`. LDFLAGS defaults to
`-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs`. Override each
independently using an exact trusted recipe, including flag order, e.g.
`--cflags='-O0 -g -pipe -fgnu89-inline' --cxxflags='-O0 -g -pipe'`
for media-sound/ttaenc-3.4.1-r1. Use `--ldflags='...'` for release
variations. Compiler additions are limited to the pinned shard's overrides.
`--timeout` sets seconds per linker invocation (default 120).

Only package when the command exits 0 and JSON `ok` is true. Select only
`evidence[*].record`. Each entry reports reference and actual SHA-256,
size, replay exit/status, diagnostics and direct objects. Join each object's
SHA-256 to `objects` for DWARF section size and producers. Keys use the
repository's build-dataset.py case convention, which differs from the
debug shard's published IDs. Join reconstructed public cases by record
filename and reference hash. The checker stops at the first invalid
candidate, so failed reports can be partial. Review `excluded` for probes,
failed links and relocatable links. Only failed probes are marked expected.
No eligible links means failure.

The outer network-isolated bubblewrap mounts inputs read-only and runs
validation, readelf, base tooling and replay.py restoration with disposable
scratch. replay.py uses a fresh inner sandbox for each GNU ld invocation.
There is no host fallback and no execution of the output. Run on a
resource-limited worker for untrusted data. Metadata is checked for consistency
and does not attest that build scripts reported every invocation honestly.

Direct objects are x86-64 ELF relocatables among non-system path operands
(including .lo, extensionless files and shell-split response words). Archives,
implicit inputs and system startup files cannot establish debug coverage.
Every direct object needs readable DWARF compilation units and producer flags
with effective -O0 and enabled debug. Unusual symlinks with absolute or
parent targets, unsupported compiler formats and duplicate cases fail closed.

Run the local negative controls with GCC, GNU readelf and zstd available.

```sh
python3 -B scripts/gentoo-corpus/debug/test_check_capture_replay.py
```

For a live negative control, copy a passing capture to a disposable directory,
replace an included record's output_sha256 with 64 zeroes and rerun against
the copy. Require exit 1, `ok=false` and replay status `differs`.

The debug checker gives the inner linker an empty /proc directory. This
avoids a second procfs mount under the outer sandbox's masked entries.
Ordinary standalone replay keeps its usual procfs. A successful evidence
entry includes the original capture_sha256, checked again after replay,
and gcc_lto status. The [coordinator](coordinator.py) rejects records
requiring GCC LTO and writes the private packer replay rows.
