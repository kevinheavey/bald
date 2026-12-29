# Private target evidence for Attribution08

Run with Python 3.11+ from the checkout root. Use a fresh private output
directory outside Git. Leave off --mirror to fetch with curl.

```sh
p=scripts/gentoo-corpus/debug/pilot/wave32part08
python3 "$p/extract.py" /tmp/private08 --mirror "$mirror"
WAVE32PART08_MIRROR="$mirror" python3 "$p/test_wave32part08.py"
```

Mirror paths follow kheavey/gentoo-linker-corpus-sources at
d816a027f196fc4fa25e17e3fa50815deac0e394. Supply SHA256SUMS, the nine
distfiles, matching gentoo/category/package ebuilds and Manifests, and
gentoo/licenses/{BSD,BSD-2,GPL-2,GPL-3,LGPL-2,LGPL-2.1,LGPL-3}.
I checked CPV, archive path, byte size, SHA-256 and LICENSE against
sources.parquet (ced4198fb5053b630111b723e75ce6d7ec3384feeafb0659679c056392441e79).
Each run checks the pinned index, all file hashes, literal ebuild LICENSE
and DIST size, BLAKE2B and SHA512.

For kheavey/gentoo-linker-corpus at 74401795299e7be1654b8dd0f72a8b41ab0f639e,
gentoo-debug/recovery-20261230/w001/part-01/SHA256SUMS hashes to
a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd.
BSD, GPL-2, GPL-3, LGPL-2.1 and LGPL-3 match its notice hashes.
BSD-2 and LGPL-2 need local texts. Supply all seven locally and omit
--public-part because review_notices.py pins an older pilot.

Use owners.json and sources/ with review_notices.py after combining
selected owners with capture mappings and installed evidence. The empty
packages map selects nothing. The synthetic interface test expects unknown
RESTRICT and no selected records for each target. Check effective LICENSE,
RESTRICT, linked objects, patches, generated files, base owners, contact
details and source obligations independently. No approvals are supplied.

## Reading members.json

Each members_sha256 pins the sorted-key Python json.dumps encoding of
one CPV's member map, including original SHA-256, excerpt paths and hashes,
gaps and unfollowed aliases. L ranges are one-based inclusive. The mirror
test independently compares every excerpt with the archive. Discard partial
output after any failure.

The scan covers .c, .cpp, .m, .h, .h.in, .y and .l, specified whole notices
and selected build helpers. It selects marked C comments and two explicit
ranges. A match can be a reference alone. It cannot establish coverage of
every file or identify which objects were linked. The 19 helper exception
excerpts stay separate from the 411 upstream selections. Review them for
source distribution, including any replacements by autotools. Review other
scripts, docs and nested payloads separately. The 53 gap entries include
five aliases and one copyright macro. See exact paths in members.json.

| Target | Review before selecting evidence |
| --- | --- |
| jal | Compare compiler v2-or-later headers to GPL-2. Check stdhdr.h, version/config headers and separate library terms. |
| milter-regex | Hartmeier's two conditions and Todd Miller's strl grants differ from a generic BSD template. Obtain generated yacc skeleton terms and check Gentoo init GPL scope. |
| maradns | Ebuild assigns GPL-2 to init. Separate Deadwood, Lua, RNG original authors and public-domain statements. Inspect locale headers, tables, utilities, tests and aliases. COPYING distinguishes tools/ej and Docker material. |
| libircclient | Resolve core LGPL v3+ versus Library GPL v2 LICENSE and LGPL-2+ metadata. Verify config template, OpenSSL linkage, five example waivers and Cocoa third-party terms separately. |
| libtlsrpt | Check sys4 AG and Boris Lohner notices, generated JSON table and version header. Include GPL v3 with LGPL v3. |
| renattach | Check v2-or-later wording against GPL-2, copyright macro, strings, utility and config headers. |
| connman-json-client | Compare Eurogiciel v2-or-later wording with Debian packaging GPL-2. Check config and two unmarked tests. |
| oidentd | Compare shipped Bison exception with actual parser and Flex output. Check netlink provenance, inet_ntop and config gaps. Verify inclusion of inet_aton Berkeley advertising and DEC terms, OpenSSH IPv6, LGPL 2.1+ getopt and Library GPL 2+ vasprintf. |
| whatmask | Check acconfig.h and config.h.in against generated configuration and Joe Laffey's file notices. |
