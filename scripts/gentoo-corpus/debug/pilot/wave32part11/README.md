# Wave 32 part 11 private target evidence

Run from the checkout with Python 3.11+ and curl. Keep the output private.
Use a fresh directory and discard partial output on any error.

```sh
p=scripts/gentoo-corpus/debug/pilot/wave32part11
work=$(mktemp -d)
python3 -B "$p/extract_wave32part11.py" "$work/review"
python3 -B "$p/test_wave32part11.py"
```

For offline extraction add `--mirror DIR`. Set `WAVE32PART11_MIRROR=DIR`
for the two additional tests covering real sources, pin drift and the sibling
review_notices.py. Mirror the original paths for SHA256SUMS, the nine
archives in targets.json, their exact ebuilds and package Manifests, and
gentoo/licenses/{Artistic,BSD,GPL-1,GPL-2,GPL-3,ISC,LGPL-2,LGPL-2.1}.
Place the [SPDX v3.26.0 exception](https://cdn.jsdelivr.net/gh/spdx/license-list-data@v3.26.0/text/Linux-syscall-note.txt)
at DIR/Linux-syscall-note. Its separate SHA-256 pin supplies actual terms
for the Netfilter header. Applicability remains open.

## Provenance and handoff

The nine CPV, archive, size, SHA-256 and LICENSE tuples were checked against
[sources.parquet](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394/sources.parquet)
(SHA-256 ced4198fb5053b630111b723e75ce6d7ec3384feeafb0659679c056392441e79).
The extractor verifies the source checksum list, files, ebuild expressions
and DIST size, BLAKE2B and SHA512 before reading members in memory.

The [public pilot](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01)
has SHA256SUMS digest a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd.
Its recipes cover fetchlog and genromfs. BSD, GPL-2, GPL-3, ISC and LGPL-2.1
match the Gentoo text hashes. Use local texts throughout because the
reviewer's optional public-part pin covers a different snapshot.

Merge only required entries from review/owners.json into separate coordinator
evidence. Preserve review/sources/wave32part11 under the reviewer's sources
root. Keep members.json for private review. Check every exceptions note,
contact detail, effective LICENSE, USE choice, installed RESTRICT, patched
and generated file, actual linked object, dependency and source obligation.
No capture selections or approval fields are supplied. Synthetic target
rows leave unknown RESTRICT and no selected records for each CPV. Perl
also lacks attribution. Keep that issue open even with generic texts.

## Interpreting members.json

Each members_sha256 pins the sorted compact JSON of that CPV's member map,
including full regular-file hashes, document references, zero-based byte
offsets, lengths and excerpt hashes. Knot distro hard links are skipped.
The scope prefixes select source suffixes in CODE. Knot follows quoted
includes recursively, including the scanner and embedded C files.
Conditional paths, examples, templates and platform alternatives can be
overinclusive. Macro includes, generated inputs, patches and build outputs
need separate comparison with actual captures.

The run covered 2,826 regular files. Of 775 candidates, 105 lacked a credit
or terms marker in extracted comments. These are lexical checks. A match
can be a reference, disclaimer or ambiguous claim. Inspect even files with
empty gaps. The 784 upstream entries include 72 whole documents. The 61
special-exception comment blocks from outside scope stay separate for
build and packaging review. This scan cannot establish completeness.

| Target | Candidates | With gaps | Decisions to retain |
| --- | ---: | ---: | --- |
| perl-headers | 5 | 5 | No upstream grant found. Trace probes, append.pl and generated system header derivatives. |
| msmtp | 40 | 1 | netrc.h points to COPYING. Verify Fetchmail provenance, LGPL helpers, MD5 fallback and TLS backend. |
| redis-knot | 72 | 1 | redismodule.h lacks markers. Resolve module versus root terms and embedded UCW, musl and OpenBSD code. |
| libnetfilter_conntrack | 85 | 53 | Check internal headers, examples, utilities, GPL versions and syscall note separately. |
| rpcsvc-proto | 27 | 3 | Check nls.h, proto.h, rquota.x, Sun and Oracle terms and generated outputs. |
| astmanproxy | 26 | 2 | Trace astmanproxy.h and md5.h. Preserve Clapper acknowledgement and check SSL terms. |
| iaxmodem | 279 | 6 | Resolve chan_iax2 permission comments, AWGN and OKI origins, bundled library versions and TIFF credits. |
| openntpd | 87 | 4 | Compare parse.c with parse.y, platform replacements and ISC summary against individual headers. |
| fastjet-contrib | 154 | 30 | Reconcile all 24 component notices, particularly three GPLv3+ plugins in the combined build. |
