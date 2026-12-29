# Mail debug retries

Run from the pinned Bald checkout on Linux amd64 with Python 3.12, curl,
GNU tar, zstd, GNU readelf and a local disposable Docker daemon. Use a
fresh private directory outside Git with several GiB free.

```bash
set -euo pipefail
m=scripts/gentoo-corpus/debug/retries/W32Mail
w=$(mktemp -d)
python3 -B "$m/test_w32mail.py"
python3 -B "$m/mail_retry.py" "$w/cache" --fetch
bash "$m/run.sh" "$w/cache" "$w/all"
```

Only fetch needs network. For an individual offline retry use a new output
path and one exact CPV, for example

```bash
bash "$m/run.sh" "$w/cache" "$w/one" mail-filter/gld-1.7-r4
python3 -B "$m/verify_mail.py" mail-filter/gld-1.7-r4 "$w/one/recaptured/mail-filter__gld-1.7-r4"
```

The runner imports the pilot's filtered base, copies inputs into a new
network-disabled container per CPV and removes the containers and image.
It runs build tools, configure probes and ebuild clean compile. It never
launches the resulting applications. Keep recaptured/ private, including
build.log, status, build.ns, archives, effective.json, records and store.
These are raw GNU BFD captures pending replay, owner, license and shard
review. No installation test, runtime test or Bald result is implied.

## Inputs

The private instance of the adjacent Audio stager uses the Mail lock and
kheavey/gentoo-linker-corpus at 74401795299e7be1654b8dd0f72a8b41ab0f639e.
The pilot gentoo-debug/recovery-20261230/w001/part-01 pins the base,
helpers and Gentoo tree 57dec8dc002a965c647f8d7acd4ffb459e7a31fc.
The source hashes in inputs.json come from kheavey/gentoo-linker-corpus-sources
d816a027f196fc4fa25e17e3fa50815deac0e394. Portage uses the tree's thin
Manifests. The expanded source Manifests have separate hashes. The exact
target ebuilds, Gentoo patches and distfiles stay unchanged.

The root packages.parquet dependencies supply CPVs, USE and BINPKGMD5.
Join runtime.parquet dependencies by CPV and objects.parquet by SHA-256
to get the pack, offset and stored size. Check both hashes on each binary
before staging. Use the pilot base for OpenSSL 3.5.9, zlib 1.4 and the
toolchain. The guest restores selected binary packages with nodeps for
compilation only. This does not reproduce the full runtime closure.

* Exim GeoIP uses GeoIP 1.6.12-r1. The published Exim target binary
  lacks the dlfunc headers and differs from the release dependency MD5.
  Generate config.h with Exim 4.100.2's buildconfig helper, dlfunc and
  local scan enabled, and use the three matching source headers. This is
  a header-only configuration, without building or installing the MTA.
* GLD uses mysql-connector-c 8.0.46 with postgres off. Keep r4's
  strict-prototype patch and CFLAGS/LDFLAGS substitutions.
* Mapson keeps USE debug off. Its release MTA was nullmailer 2.2-r2 via
  virtual/mta-1-r2. The published target binary has a different MD5.
  Supply the sendmail path to configure and a mailbox directory. Neither
  needs a running mail service.
* Asmail keeps jpeg off. Restore the nine release X libraries and copy
  xorgproto 2025.1 headers from the upstream tarball (SHA-512 checked
  against the pinned x11-base/xorg-proto Manifest). Its configure script
  strips literal -g. Override CCFLAGS at make time, preserving _REENTRANT.

The pilot compile script exits before its archive hook. Install the hook
before capture and check compile-phase A against the locked archive and
effective.json. Check CFLAGS, CXXFLAGS, USE, installed binary identities,
successful target links and DWARF producer flags in hashed relative inputs.

## Local attempts

Root release metadata has deps_exit 0 and lld_exit/bfd_exit 1 for the
three mail-filter CPVs, with empty compiler flags. Asmail succeeded at
-O2 -pipe. The following failures were observed independently in the
offline pilot environment with GCC 16.2.1_p20260926.

* Exim GeoIP failed compilation at both log_write calls. Exim 4.100.2
  takes flags followed by a const char format. Apply the embedded Portage
  user patch removing the obsolete leading argument and unsigned cast.
  The retry linked exim-geoipv6-dlfunc.so with one verified producer.
* GLD failed at sockets.c lines 643 and 726. getpeername and accept expect
  socklen_t pointers. The second user patch changes both size_t locals.
  The retry linked gld with five verified producers.
* Mapson reached compilation but fastmint_library.c:92 called
  SHA1_Transform without a declaration. The user patch declares the
  existing libsha1.c function in the non-OpenSSL branch of its header.
  The retry linked mapson with 17 inputs including three archives and
  52 verified producers. Asmail passed on its first attempt with the
  CCFLAGS override and ten verified producers.

Each successful build recorded the exact archive from inputs.json,
-O0 -g -pipe for both compiler variables and the inherited linker flags
-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs. The linker option
does not set compiler optimization. The first batch failed overall. The
three corrected retries reused its verified seeds and filtered image in
fresh containers. Image cleanup initially conflicted with the last retry
and succeeded once it exited. No single combined rerun was needed to
verify the four independent captures.
