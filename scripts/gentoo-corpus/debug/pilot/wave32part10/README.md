# Wave 32 part 10 private notice evidence

Run from the checkout root with Python 3.11+ and curl. Keep both the cache
and outputs outside Git. Use a new output directory each time.

```sh
umask 077
p=scripts/gentoo-corpus/debug/pilot/wave32part10
work=$(mktemp -d)
python3 -B "$p/extract10.py" --fetch "$work/cache" "$work/review"
python3 -B "$p/extract10.py" "$work/cache" "$work/repeat"
diff -qr "$work/review" "$work/repeat"
ATTR10_CACHE="$work/cache" python3 -B "$p/test_wave32part10.py" -v
```

The pilot part2 helpers verify the SHA256SUMS pins for the sources release
d816a027f196fc4fa25e17e3fa50815deac0e394 and public part
74401795299e7be1654b8dd0f72a8b41ab0f639e,
gentoo-debug/recovery-20261230/w001/part-01. Only generic GPL-2 and
LGPL-2.1 texts come from that part. Use explicit texts with review_notices.py
because its public-part fallback pins another release.

Check evidence.json archives against capture recipes before merging owners
into private evidence. Preserve sources/wave32part10 under the reviewer's
sources root. Supply packages, other owners, effective LICENSE and installed
RESTRICT independently. The test uses synthetic recipe rows and expects
unknown RESTRICT and no selected records for every target. Read every
exceptions entry and inspect legacy encodings and contact details privately.

Ranges are one-based inclusive original bytes grouped by span. Paths are
relative to root. The members_sha256 pin hashes Python's default
json.dumps(members, sort_keys=True) encoded as UTF-8, mapping every scoped
regular path to its full SHA-256. RPC2 covers lib-src/rpc2 plus top-level
AUTHORS. mtink uses the regular html/LICENCE behind the root symlink.
The private archives map includes those individual hashes and per-file gaps.
Gaps flag absent attribution or terms markers in selected excerpts for the
CODE suffixes, including every unselected code file. Even both markers
together cannot establish scope, version, ownership or permission.

The extractor checks Gentoo Manifest size, BLAKE2B and SHA512 for ebuilds,
distfiles and patches. In a separate scratch run all 14 patches applied
in ebuild order with GNU patch -p1 from the package source directories.
All 189 excerpts remained present byte for byte. Recheck generated files,
ebuild substitutions, build tooling, documentation, optional backends and
actual linked inputs before use. No capture, rebuild, redistribution
decision or source-obligation review is included.
