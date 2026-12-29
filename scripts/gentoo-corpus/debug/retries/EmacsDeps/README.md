# Offline Emacs dependency recovery

Use a disposable Linux amd64 Docker worker with Bash, Python 3.12, curl,
zstd and GNU readelf. Use private, single-writer scratch outside Git.
From the Bald root, populate the cache anonymously, then run offline.

```bash
set -euo pipefail
m=scripts/gentoo-corpus/debug/retries/EmacsDeps
w=$(mktemp -d)
echo "$w"
python3 -B "$m/stage.py" "$w/cache" --fetch
bash "$m/run.sh" "$w/cache" "$w/job" >"$w/evidence.log"
```

Append exact CPVs from lock.json to select a subset. Give each retry a
new output directory. To stage only, use
`python3 -B "$m/stage.py" "$w/cache" --stage "$w/inputs"`.
Staging checks every cached digest again. The host runs the pinned pilot
tar filter and copies files. Portage and all package commands run in
network-disabled containers with no host mounts or forwarded credentials.
A temporary local image shares the default bootstrap across fresh target
containers. Vterm uses its own dynamic-loading bootstrap. Nothing is pushed.

## Pins and scope

* kheavey/gentoo-linker-corpus at
  74401795299e7be1654b8dd0f72a8b41ab0f639e, pilot
  gentoo-debug/recovery-20261230/w001/part-01. The pinned checksum list
  authenticates provenance, the filter and configure/compile/capture helpers.
  Use its base tar 856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843,
  Gentoo tree 57dec8dc002a965c647f8d7acd4ffb459e7a31fc, amd64 23.0 profile,
  GCC 16, GNU ld.bfd 2.47, -j4 and unchanged debug ebuild clean compile.
* kheavey/gentoo-linker-corpus-sources at
  d816a027f196fc4fa25e17e3fa50815deac0e394 supplies target archives,
  Emacs and its patchset, and liblockfile. The pinned Gentoo tree supplies
  ebuilds, eclasses, patches and thin Manifests. Gentoo project downloads
  supply the shared eselect archive and emacs-common. GitHub supplies utfcpp.
  Portage checks DIST digests inside the guest.
* lock.json records packages.parquet dependency metadata. Build both
  selectors 1.20, emacs-common-1.14, liblockfile-1.17 and emacs-31.1-r5
  from pinned sources. Only vterm overrides Emacs USE with dynamic-loading.
  EMMS also builds utfcpp-4.0.6. Source rebuilds match CPV, slot and USE.
  Historical BINPKGMD5 and BUILD_TIME are provenance for those rebuilds,
  not claims of bit-identical binaries. For TagLib and libvterm, join
  runtime.parquet dependencies to objects.parquet. Verify decompressed
  GPKGs by SHA-256 and release BINPKGMD5, then check installed MD5.
  VM retains ssl. Its runtime-only stunnel and account packages are omitted.
  No target install, package tests, replay, notice review or publication.

## Observed offline captures

These are actual compile results from the guest steps. Hash prefixes
identify this run's reference outputs. They are not reproducibility gates.
Each compile-phase A matched the listed archive. Every direct object had
a GNU 16.2.1 producer with -O0 and -g. Counts deduplicate by SHA-256 per CPV.

| app-emacs CPV | A | Direct objects | Output and SHA-256 prefix |
|---|---|---:|---|
| doxymacs-1.8.0-r6 | doxymacs-1.8.0.tar.gz | 1 | doxymacs_parser 8b33decb35ce |
| emms-24 | emms-24.tar.gz | 1 | emms-print-metadata cd4378c7862b |
| gnuserv-3.12.8-r8 | gnuserv-3.12.8.tar.gz | 4 | gnuserv 409763dac16b, gnuclient ef5fbf716285 |
| vm-8.2.0_beta-r1 | vm-8.2.0b.tgz | 4 | base64-decode 228ee620270d, base64-encode 5f764ad862d2, qp-decode a6d0efa1792a, qp-encode ee42c5618bb4 |
| vterm-0.0.2_p20240705 | vterm-0.0.2_p20240705.tar.gz | 3 | vterm-module.so c09021400373 |

Keep logs, store, records and all other raw files private. Recheck using
`python3 -B "$m/verify.py" "$cpv" "$w/job/results/$cpv"`.
The checker reads the primary outputs, validates stored inputs and reports
full hashes and DWARF producers. Run the separate corpus check_capture.py
replay gate before considering any capture for packaging.

## Plan tests

The first test needs no downloads. The second requires PyArrow, the three
release indexes and an independent sources.py stage. Neither builds packages.

```bash
python3 -B "$m/test_emacsdeps.py"
url=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
for table in packages runtime objects; do
    curl -qfsSL "$url/$table.parquet" -o "$w/$table.parquet"
done
mapfile -t cpvs <"$w/job/seed/packages"
python3 -B "$m/../../sources.py" --cache "$w/source-cache" --out "$w/src" "${cpvs[@]}"
python3 -B "$m/test_emacs_release.py" "$w" "$w/src" "$w/job"
```
