# LegacyNet debug retries

From the pinned Bald checkout on amd64 Linux, use a fresh scratch directory
and a local Docker daemon. Staging uses anonymous HTTPS, Bash, curl, GNU tar
and zstd. With Python 3.12 and uv, run

```bash
set -euo pipefail
w=scripts/gentoo-corpus/debug/retries/W32LegacyNet
scratch=$(mktemp -d)
uv venv "$scratch/venv"
uv pip install --python "$scratch/venv/bin/python" pyarrow==27.0.0 pyelftools==0.33 zstandard==0.26.0
source "$scratch/venv/bin/activate"
bash "$w/fetch.sh" "$scratch/in"
python -B "$w/test_w32_legacy_net.py"
python -B "$w/retry_net.py" "$scratch/in" "$scratch/retry"
```

After staging, the runner works offline. For a separate control run use

```bash
python -B "$w/retry_net.py" "$scratch/in" "$scratch/control" --mode baseline
```

Use a new output path each time. Repeat `--cpv` with exact target names for a
subset. A failed compile or object check makes the overall run fail. Setup
and integrity errors can abort the run early. Keep scratch data outside Git.

## Provenance and dependency scope

The root packages.parquet and data/pack-00004.tar are from
[kheavey/gentoo-linker-corpus](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01).
The pilot supplies filter.py and the configure, compile and capture scripts.
The checkout supplies collect.py and ld-capture.py. The LegacyC helper
checks SHA-256, launches fresh containers with `--network=none`, copies
files with docker cp and removes each container. No host mounts, credentials,
target installation, application runs or uploads are needed. The only build
phases requested are `ebuild ... clean compile`. Configure probes and build
tools run inside the guest. The imported image is removed after the batch.

pins.json binds each archive and the generated recipe.json from sources.py
at source revision d816a027f196fc4fa25e17e3fa50815deac0e394. The recipe
covers the ebuild, patch files, configuration and full Manifest. Compare
DIST lines with the thin Manifest in Gentoo tree
57dec8dc002a965c647f8d7acd4ffb459e7a31fc. The runner checks the tarball
and the selected files before importing the base.

Use seed/dependencies.json for the 304 common VDB records from rsync-bpc.
The guest checks the installed set, SLOT, USE, BUILD_TIME and BINPKGMD5.
release.json records the extra rows, including targets present after successful
release builds. Those target rows are excluded from prerequisites.
The dnrd and gopher acct-group and acct-user pairs (all 0-r2) are runtime
dependencies only. Leave them out of compile-only guests. The base includes
dev-libs/popt-1.19-r1, virtual/acl-2.4.0, virtual/ssh-0-r2 and
net-libs/libtirpc-1.3.7-r2. Netkit also needs rpcgen. Build
net-libs/rpcsvc-proto-1.4.4-r1 in its guest before enabling link capture
and copy only the generator into /usr/local/bin. This replaces the release
binary package with MD5 41da85817eaa043e89fe1a7b69785d85 for this build.

## Measurements

Docker 28.4.0 on x86-64, Gentoo amd64 23.0, GCC 16.2.1_p20260926 and
GNU ld.bfd 2.47.0. All five retries used `-O0 -g -pipe` for both languages
with the following extra C flags. The release linker flags stay
`-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs`. The linker optimization
option does not change the compiler optimization level.

| Target | Pilot control | Retry | Selected link and direct object count |
| --- | --- | --- | --- |
| dnrd | rand.c and qid.c fail on isaac and randinit prototypes | -std=gnu17 | dnrd 17 |
| gofish | undefined write_str in http.o | -fgnu89-inline | gofish 7, mkcache 3 |
| netkit-bootparamd | exit 0, rejected because configure adds -O2 after -O0 | -std=gnu17 and DEBUG=1 | bootparamd 4, callbootd 3 |
| rsync-bpc | lib/pool_alloc.c rejects the pool->bomb callback type and argument | -std=gnu17 | rsync_bpc 66 |
| multisort | undefined in_word_set at multisort.c line 221 | -fgnu89-inline | multisort 1 |

The netkit ebuild keeps libtirpc and adds `-I/usr/include/tirpc`.
Setting DEBUG in the guest Portage bashrc selects configure's debug branch.
The producer records two identical -g flags. GNU17 was part of this tested
combination. Its independent necessity for netkit was not tested.
The rpcgen build uses release flags and runs before capture. The rsync-bpc
USE set includes acl and excludes lz4 and xxhash.

The pilot writes A at compile time. Check it against pins.json and the
archives file, then check effective USE against the release, CFLAGS and
LDFLAGS, link exit status, direct object counts, sizes, SHA-256 and DWARF
producers. dnrd's tcp.o has TCP disabled and no compilation unit. Require
no allocated payload except notes and inspect the producer in .debug_str.
Counts include shared objects once per link and omit system startup objects.
The checks exclude configure probes and do not establish replay, notice
coverage or publication readiness.

The measured controls and retries ran in separate batches using the same
filtered image. The runner reuses LegacyC's dialect directory names.
GNU17 captures go under gnu17/ and the default-dialect captures under
baseline/ even for the inline retry. Each category__package-version result
keeps its own compile.sh and configure.sh. The adjacent .log records the
attempt. Recheck the complete retry output and generated script hashes with

```bash
W32_INPUTS="$scratch/in" W32_RESULTS="$scratch/retry" python -B "$w/test_w32_legacy_net.py" -v
```

For split retry batches, separate output roots in W32_RESULTS with colons.
Supply one successful capture per target. Omit the control outputs.
