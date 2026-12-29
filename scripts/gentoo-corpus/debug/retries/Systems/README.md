# Systems debug retries

Use amd64 Linux, Python 3.12+, curl, zstd, GNU readelf and a disposable
Docker daemon. Run from the Bald root with a private scratch directory.

```bash
set -euo pipefail
d=scripts/gentoo-corpus/debug/retries/Systems
w=$(mktemp -d)
python3 "$d/test_systems.py"
python3 "$d/retry.py" "$w/cache" --fetch
# No network required below. Use a fresh output path.
bash "$d/run.sh" "$w/cache" "$w/run"
```

Append one or more exact CPVs from inputs.json to the runner to select a
subset. To stage only, use `python3 "$d/retry.py" "$w/cache" --stage "$w/plan"`.
Both modes recheck the cached inputs. The runner uses the Audio retry's
Docker and binary staging approach. It imports the filtered release base
and copies files into fresh networkless guests without host mounts. Only
the guests install dependencies or execute recipes and package tools.

## Input evidence

The public dataset kheavey/gentoo-linker-corpus at
74401795299e7be1654b8dd0f72a8b41ab0f639e supplies
gentoo-debug/recovery-20261230/w001/part-01. Its pinned SHA256SUMS
authenticates provenance.json and the four unmodified build helpers.
Provenance pins the release pack, base.tar, Gentoo tree archive at
57dec8dc002a965c647f8d7acd4ffb459e7a31fc and the two Bald helper
hashes checked against this checkout. The capture hook saves A during
compile, before Portage drops it from the final environment.

inputs.json records the exact tree recipe, patch and Manifest hashes.
Source rows come from kheavey/gentoo-linker-corpus-sources at
d816a027f196fc4fa25e17e3fa50815deac0e394, sources.parquet by CPV.
For Lua and bglibs join runtime.parquet dependencies by target CPV
and dependency SHA-256 to objects.parquet pack, offset and stored_size.
The runtime index SHA-256 is
96809a1c395dac2c02c58aac39bca353dc8ef572342279cde1a078d97454d2ff.
Cross-check decompressed binary MD5 against packages.parquet dependencies
and verify installed BINPKGMD5 and USE after capture. CMake 4.3.6 and
Ninja 1.13.2-r1 are already in the pinned base. The compile-only build
does not request the optional manpage target or install runtime rsync.

The release records dev-lang/go-1.27.4 (BINPKGMD5
6f2572dd49a44be847a4f3106f7aa70b) but the runtime index supplies no
matching binary. Use the official linux-amd64 toolchain of the same version
pinned via https://go.dev/dl/?mode=json&include=all. This is a substitution.
Keep vendored modules offline, disable Go optimization and inlining, and
force external linking to capture GNU ld inputs.

## Raw capture checks

Each recaptured/category__PF directory retains build.log, retry.json, status,
build.ns, archives, effective.json, installed records, link records and
the compressed store. Recheck with `python3 "$d/check_capture.py" DIR`.
evidence.json records only successful final links, the hashes of their
package objects and producer strings from hash-verified DWARF. The checker
requires the expected object names and checks every compilation unit in
the local archive. System startup files and installed libraries are outside
the target producer check. Keep the output private pending replay, eligibility,
input ownership and notice review. No application or replay tests were run.

Observed on the pinned base with GCC 16.2.1 and GNU ld 2.47, using
`ebuild clean compile` and the pilot's -O0 -g -pipe flags:

* app-admin/lsyncd-2.3.1 produced one link with four C objects, including
  the two generated from Lua. Explicitly select lua5-3 to meet REQUIRED_USE.
  Exclude six CMake configure records.
* sys-apps/ucspi-proxy-1.1-r1 produced five links (base, http-xlate, imap,
  log and pop3). Check 12 distinct direct objects and all three archive
  members, including the repeated ucspi-proxy.o. The ebuild adds -std=gnu17.
* app-admin/cronlocker-0.5.0 produced one external link to b001/exe/a.out.
  Require the Go log's copy to cronlocker and exclude six intermediate and
  probe records. Go updates the build ID after linking, so the link output
  hash covers the pre-update executable. CGO_CFLAGS adds -grecord-gcc-switches
  to override Go's suppression of producer flags. All 20 cgo C objects
  and the C inputs above report -O0 and -g. The separate gcc_amd64.S
  object reports GNU AS. In go.o, 199 units including main report -N -l,
  and 37 runtime/internal units report -l without -N. Neither Go nor
  assembly establishes literal GCC flags. Treat this as a mixed-language
  candidate with those limitations.

results.json gives example raw linker output digests and counts from the
first verified captures. They are observations, not reproducibility gates.
The retry does not fix temporary names, timestamps or Go build IDs.
