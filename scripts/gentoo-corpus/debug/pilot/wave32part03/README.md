# Wave 32 part 03 private target evidence

Run from the checkout root with Python 3.11+ and curl. Use fresh private
output directories outside Git. Omit `--fetch` for offline use.

```sh
p=scripts/gentoo-corpus/debug/pilot/wave32part03
work=$(mktemp -d)
python3 -B "$p/extract_wave32part03.py" --fetch "$work/cache" "$work/review"
WAVE32PART03_CACHE="$work/cache" python3 -B "$p/test_wave32part03.py" -v
```

The nine CPV, file, size, SHA-256 and license tuples were checked against
`sources.parquet` (SHA-256
`ced4198fb5053b630111b723e75ce6d7ec3384feeafb0659679c056392441e79`)
in kheavey/gentoo-linker-corpus-sources at
`d816a027f196fc4fa25e17e3fa50815deac0e394`. The extractor uses Pilot2's
pinned source checksums, verifies Gentoo DIST, EBUILD and AUX entries
(size, BLAKE2B, SHA512) and checks literal LICENSE assignments.

The cache's part/ subtree uses kheavey/gentoo-linker-corpus at
`74401795299e7be1654b8dd0f72a8b41ab0f639e`,
`gentoo-debug/recovery-20261230/w001/part-01`. Its pinned manifest supplies
BSD, GPL-2, GPL-3, LGPL-2.1 and ISC texts. Gentoo supplies MIT, public-domain,
LGPL-2 and Apache-2.0. The batctl archive references Linux-syscall-note
by identifier. The cache root holds its supplemental text from Linux
commit `830b3c68c1fb1e9176028d02ef86f3cf76aa2476`, pinned separately.
Pass explicit texts to review_notices.py and omit its older --public-part.

Each range groups space-separated member names relative to root. Use
one-based inclusive lines or all for original bytes. members_sha256 hashes
Python's sorted-key JSON encoding of the relative name to full SHA-256
map for selected members and all .c, .h, .l and .y files. The private
evidence.json archives map exposes each hash and its ranges. Empty ranges
flag files without selected excerpts. Selected ranges can be credits or
cross-references alone. Review every package's exceptions and compare
against actual objects, options, headers, generated files and patches.

| Target | Selections | Files without selections | Review focus |
| --- | ---: | ---: | --- |
| tpipe | 4 | 0 | GPL grant and Library GPL references |
| mures | 91 | 6 | Lua conditions, SDL Lesser GPL version and unmarked wrappers |
| cvoicecontrol | 33 | 1 | UMASS preservation and references, realfftf grant, acconfig.h |
| pure-ftpd | 24 | 112 | BSD variants, advertising, PAM, Stevens examples and package-wide terms |
| libnetfilter_queue | 10 | 10 | Unversioned header, Linux headers, utilities and examples |
| fetchmail | 90 | 23 | TLS versions, older uid_db exemption, Samba, Bison, gettext, sdump and MD5 scope |
| batctl | 78 | 0 | UAPI exception and MIT/ISC attribution |
| linux-eoip | 9 | 0 | GPL-2 metadata versus GPL v3+ programs and Apache minIni |
| sntpd | 6 | 2 | Fork history, logit.c and server.c |

In a scratch comparison, all 345 selections matched after applying the
12 package patches with GNU patch -p1 in ebuild order (mures save patch
under src/). The microphone_config.c copyright string moved from line
1373 to 1371. The recipes read unmodified archives. This comparison excludes
sed steps, regeneration, toolchain overrides and builds. Review helper,
documentation and asset terms separately for source distribution.

Merge only matching owners from evidence.json with private packages and
base evidence. Preserve sources/wave32part03 under --sources. Review contact
details and original encodings including Pure-FTPd AUTHORS and THANKS before
staging. The integration test supplies synthetic effective LICENSE values
and expects unknown RESTRICT and no selected records for every CPV. Obtain
both from real build evidence. No approval or redistribution decision follows.
