# Storage debug retries

Use an amd64 Linux Docker worker with Python 3.12, curl, GNU tar, zstd and GNU
readelf. From the repository root, use a fresh private directory outside Git.

```bash
set -euo pipefail
s=scripts/gentoo-corpus/debug/retries/Storage
w=$(mktemp -d)
python3 -B "$s/retry.py" "$w" --fetch
bash "$s/run.sh" "$w" "$w/run"
STORAGE_RUN="$w/run" python3 -B "$s/test_storage.py"
```

Fetch uses anonymous public downloads. The offline stage checks the pilot
SHA256SUMS, provenance, base tar, tree, scripts, recipe files, distfiles and
binary packages. Use a new output path per retry. Each target runs in a
fresh networkless container with copied inputs and no host mounts. Retain
the build log and raw corpus under run/recaptured outside Git. The pilot
capture.sh records A at compile time and replaces the saved environment's
value. Treat output as untrusted. Only storage.json outputs are candidates.
The producer checks cover direct package objects. Archive members, replay,
application tests, redistribution review and packaging remain separate.

## Rebuild the lock

With PyArrow installed, use the same private directory. The release indexes
supply binary USE, BINPKGMD5, SHA-256 and compressed ranges. The source stage
uses d816a027f196fc4fa25e17e3fa50815deac0e394. Its expanded Manifest is
reduced to DIST lines for comparison with Gentoo 57dec8dc002a965c647f8d7acd4ffb459e7a31fc.

```bash
r=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
for name in packages runtime objects; do
    curl -qfsSL "$r/$name.parquet" -o "$w/$name.parquet"
done
python3 "$s/../../sources.py" --cache "$w/cache" --out "$w/src" \
    dev-db/libiodbc-3.52.15-r1 mail-filter/spamprobe-1.4d-r3 sys-apps/duc-1.4.5
python3 "$s/evidence.py" "$w" | cmp - "$s/inputs.json"
```

## Build choices and evidence

The pilot is gentoo-debug/recovery-20261230/w001/part-01 at the release
revision above. Its provenance pins the base, helper hashes and Gentoo
tree. Each staged compile.sh sets the pilot debug flags for both C and C++,
including the following target-specific additions. No ebuild, patch or
upstream file is changed. The base provides GCC 16.2.1, GNU ld.bfd 2.47,
autoconf 2.73-r2, automake 1.19 and ncurses 6.5_p20251220. The two extra
packages are installed with binary-only Portage, without dependency solving.
The verifier checks their installed USE and BINPKGMD5, input ownership and
SHA-256 of the linked shared libraries.

* libiodbc keeps GTK disabled. Under GCC 16's C23 default, connect.c:274
  calls hproc with three arguments where the declaration now allows zero.
  Add -std=gnu17 for the old declaration rules. This is a C build. The
  general check_capture.py replay gate currently excludes that flag from
  its allowlist, so this case needs separate review before replay.
* SpamProbe's unsuccessful release configuration omits berkdb. Configure
  looks for db.h and a database library even with image support disabled.
  Enable berkdb and install sys-libs/db-5.3.28-r11 using the runtime row of
  app-crypt/heimdal-7.8.0-r3. This donor supplies libdb-5.3.so. The final
  link also uses five local static libraries. The direct-object count
  excludes their members.
* Duc retains ncurses and tokyocabinet. Its own runtime row supplies
  dev-db/tokyocabinet-1.4.48-r3 and libtokyocabinet.so.9.11.0. Automake
  compiles disabled backends such as db-kyoto.c. Apply the pilot's -g3
  -fno-eliminate-unused-debug-symbols -fno-eliminate-unused-debug-types
  additions to retain compilation units.

| Target | Final outputs | Distinct direct objects | Excluded configure probes |
| --- | --- | ---: | ---: |
| libiodbc | libiodbc.so.2.1.30, libiodbcinst.so.2.1.30, iodbctest, iodbctestw | 38 | 33 |
| spamprobe | spamprobe | 31 | 5 |
| duc | duc | 30 | 15 |

The observed producers include -O0 and -g on every direct object. Run the
focused test with STORAGE_RUN to repeat the checks on the stored bytes.
Raw output hashes identify a capture only. No replay verdict is issued.
