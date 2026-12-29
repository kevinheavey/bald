# Video debug retry

Use amd64 Linux, Python 3.12+, curl, zstd and a disposable Docker daemon.
From the Bald root use a private directory outside Git with one writer.

```bash
set -euo pipefail
a=scripts/gentoo-corpus/debug/retries/Video
work=$(mktemp -d)
python3 "$a/retry.py" "$work/cache" --fetch
# Offline from here. For a subset append exact CPVs after the output directory.
bash "$a/run.sh" "$work/cache" "$work/run"
python3 -B "$a/test_video.py"
```

Reuse the verified cache with a fresh run directory each time. Staging rechecks
hashes offline. The runner imports the pilot-filtered base and copies files into
a separate networkless container per CPV, without host mounts or credentials.
The guest installs only the listed local binary packages with dependency
resolution disabled, then runs the pilot's ebuild clean compile capture.
No target executable needs to run. Keep raw logs and stores outside Git.

## Pins

The corpus revision 74401795299e7be1654b8dd0f72a8b41ab0f639e supplies
gentoo-debug/recovery-20261230/w001/part-01. Its pinned SHA256SUMS authenticates
the four build helpers and provenance.json. The latter pins Bald capture tools
at f15fd196e30a6a5f5f352730675f6e95a00b7712, Gentoo
57dec8dc002a965c647f8d7acd4ffb459e7a31fc and the base tar
856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843.
Use the tree Manifests, ebuilds and patches unchanged. The distfile paths and
SHA-256 values in inputs.json come from sources.parquet at sources revision
d816a027f196fc4fa25e17e3fa50815deac0e394.

For each exact CPV, packages.parquet dependencies supply BINPKGMD5.
Both DVD runtime.parquet rows identify the same libdvdread-7.1.1 with css
and libdvdcss-1.4.3. Join their SHA-256 values to objects.parquet for pack,
offset and stored_size (size in inputs.json). Check both hashes on decompressed
gpkg files and the installed BINPKGMD5 after compilation. The pilot provenance
pins packages.parquet and objects.parquet. The runtime.parquet SHA-256 is
96809a1c395dac2c02c58aac39bca353dc8ef572342279cde1a078d97454d2ff.
The failed dvbsnoop release has no runtime row. Its linux-headers-6.18 and
autotools come from the pinned base. Check these VDB records for all three.

## Evidence

Under run/recaptured/media-video__PF inspect build.log, status, archives,
effective.json, records/installed.json, records/links-bfd, store and final.json.
The unchanged pilot capture hook saves A during compile. Require the exact
archive in both archives and effective.json. Only the successful compile link
matching the expected work path and final ELF digest qualifies. Keep configure
probes in the raw records for audit. Only the record named in final.json is
selected. Inspect DW_AT_producer in the linked binary to cover temporary
objects and linked archive members. These are raw captures awaiting independent
replay, coverage and publication checks.

## Observed results

GCC 16.2.1 defaults to C23. With unmodified pilot flags dvbsnoop failed in
sectables.c at the callback table and the two-argument call on line 409.
Under C23 the empty parameter list specifies zero parameters. In the staged
compile.sh add -std=gnu17 only to dvbsnoop CFLAGS. Preserve -O0 -g -pipe
for all three packages and the profile LDFLAGS. No recipe edits were needed.

Two GNU17 trials differed in all 15 static archive hashes and in the ELF.
src/misc/cmdline.c embeds __DATE__ and __TIME__. The guest compile hook sets
SOURCE_DATE_EPOCH to 1797294505, the pinned tree tar root mtime, and requests
deterministic ar and ranlib metadata through MAKEFLAGS only for dvbsnoop.
The pilot's compile hook still records A. These choices leave the release
sources and ebuild intact.

The following counts come from successful offline builds. All final units
reported -g and -O0. The audit checks distinct uncompressed SHA-256 inputs
of the selected record against the copied store and checks both DVD owners.
Run `python3 -B "$a/audit_video.py" "$work/run"/recaptured/*` to repeat the
input checks separately. Excluded counts cover every other captured link.

| PF | Units | Inputs | Excluded | Final ELF SHA-256 |
| --- | ---: | ---: | ---: | --- |
| cpvts-1.2-r1 | 1 | 24 | 0 | 98fc0ce98c198be068eeeeb9171b8a0f6bb806f06291603e401a2482e8bc84de |
| dvbsnoop-1.4.50-r3 | 103 | 34 | 5 | 75a3ddf35c6fce3c3a9ef48cdb016ffe331d53106c5cdc560859d1157adeee2b |
| lsdvd-0.17 | 4 | 24 | 3 | 5fc48053ad58dcca68534855c7edf0d2a49af71b3420afc352006e877b1805cf |

Two independent container builds per package matched on final ELF digest,
producer rows and the sorted input digest list. Record names, temporary paths
and timings vary. This comparison does not establish replay success.
