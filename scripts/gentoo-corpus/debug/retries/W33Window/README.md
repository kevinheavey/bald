# W33Window debug retries

Run from the Bald checkout on Linux amd64. Use Bash, CPython 3.12, curl,
zstd, GNU ar and readelf, and a disposable Docker daemon at
`/var/run/docker.sock`. Reserve at least 12 GiB for the cache, staging,
Docker layers and captures. Keep the workspace private and outside Git.
Use one writer and a new output directory per attempt.

```bash
set -euo pipefail
umask 077
d=scripts/gentoo-corpus/debug/retries/W33Window
w=$(mktemp -d)
echo "$w"
# Skip the uv steps if the three Python dependencies are already available.
export UV_CACHE_DIR="$w/uv"
uv --no-config venv --no-project --no-python-downloads --python "$(command -v python3)" "$w/venv"
uv --no-config pip install --python "$w/venv/bin/python3" --only-binary :all: --no-deps \
    --system-certs --index-url https://pypi.org/simple --require-hashes -r "$d/requirements.txt"
source "$w/venv/bin/activate"

# Anonymous HTTPS, before running any builds.
python3 -B "$d/window.py" "$w/cache" --fetch

# Offline. A stage alone does the same input checks without Docker.
python3 -B "$d/window.py" "$w/cache" --stage "$w/plan"
bash "$d/run.sh" "$w/cache" "$w/run"
W33_WINDOW_RUN="$w/run" python3 -B "$d/test_w33_window.py" -v
python3 -B "$d/../../producer_gate.py" --captures "$w/run/recaptured" > "$w/producers.json"

# Optional byte comparison in seven more offline guests.
W33_WINDOW_CACHE="$w/cache" W33_WINDOW_RUN="$w/run" python3 -B "$d/test_w33_relink.py" -v
```

To retry a subset, pass distinct exact CPVs after the cache on window.py or
after the output on run.sh. For example, after fetching all five, use
`bash "$d/run.sh" "$w/cache" "$w/again" x11-plugins/wmweather+-2.18-r1`.
Without W33_WINDOW_RUN the focused tests use only fixtures. The integration
tests expect a complete batch. They recheck the seeds and Gentoo DIST
checksums and recompute the evidence after Docker cleanup.

## Pinned inputs

* [Corpus](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01)
  at `74401795299e7be1654b8dd0f72a8b41ab0f639e`, pilot
  `gentoo-debug/recovery-20261230/w001/part-01`. The pilot's SHA256SUMS
  pins filter.py, configure.sh, compile.sh and provenance.json. Verify
  ld-capture.py and collect.py against that provenance. The base tar's
  SHA-256 is `856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843`.
  Gentoo tree `57dec8dc002a965c647f8d7acd4ffb459e7a31fc` supplies the
  profile, eclasses, licenses, ebuilds and patches.
* [Sources](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394)
  at `d816a027f196fc4fa25e17e3fa50815deac0e394`. Use sources.py with
  each target's exact USE. The recipe hashes in window.py cover archive
  names, sizes, SHA-256s, URLs and recipe files. Match the tree to those
  files, comparing only DIST lines for Gentoo's thin Manifests.

| Target in x11-plugins | Observed compile A | Distfile SHA-256 |
| --- | --- | --- |
| wmbattery-2.56 | wmbattery-2.56.tar.gz | `659d7c1a11ab90f8a74f3f465f36665d4802d5f03a4799b49f1fdd15f1b7a188` |
| wmclockmon-1.0.0 | wmclockmon-1.0.0.tar.xz | `14590a6fe5159ed1b9e848bd54ddbf9a0483a6727b9e689a3e5ed385daa17fdf` |
| wmfire-1.2.7 | wmfire-1.2.7.tar.gz | `c557085b6feca295c5d1c11bd19374dac47d23056a24538fae356b5d7f909626` |
| wmforkplop-0.9.3-r3 | wmforkplop-0.9.3.tar.gz | `1510a99bce9f20db67560af4d13d94477ef5e1926adc769e783434d77b0f9d5b` |
| wmweather+-2.18-r1 | wmweather+-2.18.tar.gz | `c0ca451aa8cd9f4fb7701e393b7288b56fb8cb358737481a9472949909194b6d` |

retry_plan.py pins the release packages, runtime and objects tables.
Join each runtime dependency to its target's installed snapshot by CPV
and USE. Reject substitutions. Download only indexed object ranges and
check the decompressed SHA-256 and BINPKGMD5. Each
`$w/run/x11-plugins__PF/plan.json` records the selection, including slot,
USE, build time and checksums. The five plans have 47 distinct GPKGs,
including two FreeType 2.15.0 variants. wmforkplop uses the one without
HarfBuzz.

## Recovery and failed attempts

Install x11-base/xorg-proto-2025.1 for the development headers from
X.Org's `xorgproto-2025.1.tar.xz` (SHA-256
`56898c716c0578df8a2d828c9c3e5c528277705c0484381a81960fe1a67668e8`).
Portage also checks the tree Manifest. Use the pilot's
default/linux/amd64/23.0, GCC 16.2.1_p20260926, GNU ld 2.47, `-j4` and
`-O0 -g -pipe` for C and C++. The `-O1` in
`-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs` applies to the linker.

* wmbattery passed with sys-power/upower-1.91.3. wmforkplop passed
  with libgtop 2.41.3 and imlib2 1.12.6. The pilot accepts ~amd64, and
  the pinned Gentoo wmforkplop patch already removes `-O3`.
* With the runtime GPKGs and X.Org headers, wmclockmon and wmfire both
  exited 1 in configure. GTK 3.24.52 reported missing `shared-mime-info`
  from gdk-pixbuf-2.0. Build x11-misc/shared-mime-info-2.5.1 with test
  disabled from the source mirror. libepoxy's private pkg-config
  requirements also include EGL and GL. Add X-enabled libglvnd 1.7.0
  from the app-accessibility/kontrast-26.08.3 runtime. Its BINPKGMD5
  `276fb008d3cd4923cc16fb95d9565dd3` matches both target snapshots.
  wmfire also uses libgtop 2.41.3.
* wmweather+ compiled with libpcre 8.45-r4, Window Maker 0.96.0-r1 and
  the base's curl 8.23.0-r1, then failed capture verification. Its PCRE
  and WRASTER macros both append `-L/usr/lib`. BFD skipped incompatible
  libraries but recorded /usr/lib/libm.so pointing through ../../lib, a
  symlink check_capture.py rejects. At compile for this CPV only, pass
  the profile LDFLAGS to make via MAKEFLAGS to remove those two extra
  search paths. Leave the ebuild, sources and symlinks unchanged.
* The next wmweather+ link passed input checks. Checking every final
  unit as target code rejected `atexit.c` from sys-libs/glibc-2.43-r7
  (GCC 15.3.0, `-O2`).
  Match this one unit against `atexit.oS` from the captured
  `/usr/lib64/libc_nonshared.a`. Both hashes are pinned in verify.py.
  The archive also matched the one in the verified base.
* Two clean builds produced identical ELFs but different hashes for the
  two wmgeneral archives. Only the timestamps in their `ar` headers
  differed. For wmweather+ set `ARFLAGS=crD` and pass `-D` to the target
  `ranlib` via the same MAKEFLAGS. The integration test checks the exact
  archive hashes, including their symbol indexes.

## Observed offline captures

The runner checks network mode none, zero mounts and no configured
environment, then copies the seed into each fresh guest. The Docker
client uses an empty config. No credentials enter the guests. Portage
installs the selected providers with dependency solving disabled. Check
CPVs, slots, USE, BINPKGMD5 and build times for the GPKGs. The five
targets are compiled only, without installing or running them.

Keep `recaptured/x11-plugins__PF/` private. Both guest.status and status
must be zero. Check every observation in archives from capture_archives.py
against effective.json and the hashed distfile. evidence.json records each
expected final link once, with the hash and size checked against its
non-executable copy in final/. Check all final link inputs, every direct object
and every target archive member. Match the name, directory and full
producer of each linked compilation unit to those inputs.

| Target | GPKGs | Outputs | Direct objects | Linked target units | Excluded probes |
| --- | ---: | --- | ---: | ---: | ---: |
| wmbattery | 12 | wmbattery | 4 | 4 | 16 |
| wmclockmon | 32 | wmclockmon, wmclockmon-cal, wmclockmon-config | 10 | 2 + 3 + 5 | 7 |
| wmfire | 29 | wmfire | 1 | 1 | 9 |
| wmforkplop | 14 | wmforkplop | 4 | 4 | 15 |
| wmweather+ | 19 | wmweather+ | 19 | 23 | 47 |

All 42 linked target units had literal `-g` and final `-O0`. wmweather+
linked four members from two wmgeneral archives. rcfile.o also passed but
was unused. libb0rken.a was empty. The single additional system unit is
listed separately in `system`.

Run test_w33_relink.py only on the completed, verified local batch. For
each link it imports an in-memory tar of that link's inputs, symlinks,
the pinned GNU ld and its private libraries. It checks the GCC plugin
against the base. The linker runs unprivileged with no capabilities,
network, mounts or credentials. Compare the raw bytes, size and SHA-256
to the capture, then discard that guest and image. All seven matched.
These are private raw captures. The separate check_capture.py sandbox
replay, ownership, notices, packing and publication remain outstanding.

The SHA-256s below identify the observed ELFs. Rebuilds may differ.

```text
c78a41f4712be46c8c6ee787c323ce43fdd3e206dba7d2b022eee51aa5577d29  wmbattery
467463984c2eaf628867fb22e7fa4cbd473e12abd94c6657bab6f007dbe447b1  wmclockmon
658544603c5f6eaf9e2aa94ba430af19191e07be886ecf9509e32d8e53cc2bc2  wmclockmon-cal
38eac26a5101ad2a2e24e6271812276591ff246c864480413968d917108b680d  wmclockmon-config
d684280c42ccd9f2e1e5340624b1d5e7ae640f08fa1c1d01cdc953f126c68765  wmfire
769880575cdd4e4358e987e2f6a25c8134656011ab52238b954e09d769015cc3  wmforkplop
fee08705f02fdcab123cf5c94cb3afe98dd56ea42151ac8f22fad821f379fde9  wmweather+
```
