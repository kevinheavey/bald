# Wave 30 part 2 target notices

From the repository root, use Python 3.11+ and curl. Keep the cache,
excerpts, staged notices and evidence private. Use fresh output directories.

```sh
p=scripts/gentoo-corpus/debug/pilot/wave30part2
work=$(mktemp -d)
python3 -B "$p/extract_wave30part2.py" --fetch "$work/cache" "$work/review"
python3 -B "$p/extract_wave30part2.py" "$work/cache" "$work/repeat"
diff -qr "$work/review" "$work/repeat"
WAVE30PART2_CACHE="$work/cache" python3 -B "$p/test_wave30part2.py" -v
```

The eleven CPV, file, size, sha256 and license tuples in targets.json
come from kheavey/gentoo-linker-corpus-sources at
`d816a027f196fc4fa25e17e3fa50815deac0e394`, sources.parquet SHA-256
`ced4198fb5053b630111b723e75ce6d7ec3384feeafb0659679c056392441e79`.
The part2 helpers check the source release SHA256SUMS pin, file bytes,
Manifest sizes, BLAKE2B and SHA512 for archives, ebuilds and listed patches.
The extractor checks literal LICENSE and reads eight generic texts from
gentoo/licenses. GPL-2, GPL-3, LGPL-2.1 and LGPL-3 also match the pinned
SHA256SUMS in kheavey/gentoo-linker-corpus at
`74401795299e7be1654b8dd0f72a8b41ab0f639e`,
`gentoo-debug/recovery-20261230/w001/part-01`. Use explicit texts with
review_notices.py. Its optional public-part pin targets an earlier recovery.

## Trace an excerpt

Paths are relative to root. FuzzyLite's two stars match across directories.
Line ranges are inclusive, starting at one, with original line endings.
The extractor reads regular tar members only. In review/evidence.json,
archives[cpv].members maps each original member, full member digest and
range to a saved path and excerpt digest. Equal bytes within one owner
share the first path. Retain this mapping privately because the reviewer
prints only basenames. The 724 selections produce 332 upstream files.
The integration test pins the entire evidence digest, checks the saved
bytes and compares the combined notices against the reviewer output.

In a separate scratch check, applying all 18 listed patches with GNU
patch -p1 in array order left every selected passage intact. For smtptools
the autotools patch precedes the two default patches and removes the
ansi2knr option. The check covers patch application only. Compare ebuild
edits, configuration, generated files and actual archive members with
the rebuild. No package builds or signature checks were performed here.

## Private handoff

Compare archives and gentoo hashes to the private recipes. Merge matching
owners and preserve the sources/wave30part2 subtree under --sources.
Leave the coordinator's packages and base entries intact. The fixture
uses source LICENSE values and an empty packages map. It expects 11
unknown RESTRICT and 11 missing selections. Verify effective flags,
capture digests, input and response file owners, and corresponding source
obligations before considering distribution. No approvals are supplied.

Read each target's review field, passed through as an exceptions warning.
In particular, resolve the contradictory FuzzyLite Apache claim, trace
cancd's uncredited kernel-list.h, check Berkeley advertising terms in
libspf2 and identify the actual SpiderMonkey objects in pacparser's
libjs.a. Compare generated JS headers with Makefile.ref and distinguish
host generators from target code. For libidn, inspect the RFC 3454
discussion in doc/specifications/rfc3454.txt lines 30–88 separately
from the reproduced terms. The unrestricted output statements do not
establish rights to input data. Check gnulib replacements, CLI versus
library grants and GLib fragments. Review conditional and build-only
material before staging, including all contact details in credits.
