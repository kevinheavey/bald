# Private target evidence for wave 32 part 12

Run from the repository root with Python 3.11+ and curl. Keep the cache,
output and staged drafts private and outside the checkout.

```sh
p=scripts/gentoo-corpus/debug/pilot/wave32part12
work=$(mktemp -d)
python3 -B "$p/extract12.py" --fetch "$work/cache" "$work/review"
W32P12_CACHE="$work/cache" python3 -B "$p/test_wave32part12.py" -v
```

Omit --fetch for offline reuse with a fresh output directory. The cache mirrors
the source revision and places the public part under public/. Both revisions,
part path and SHA256SUMS digests are pinned in extract12.py. The nine archive
paths, sizes, hashes and license expressions were matched to sources.parquet
at the source revision. Extraction checks the release hashes, Gentoo EBUILD
and DIST Manifest entries and literal LICENSE assignments. None of the nine
appears in the pilot recipes. The three Gentoo texts match the pilot bytes.

## Evidence and limits

Each targets.json members entry selects a complete file (null) or inclusive
one-based lines. The extractor also selects matching C-style comments from
the CODE suffixes and special exception paragraphs from the listed Autotools
helpers. The inventory SHA-256 covers the sorted-key Python JSON encoding
of member names, whole-file SHA-256s and spans (start byte, exclusive end,
excerpt SHA-256). Identical excerpts share one file per target and group.
Use the digest to recover every contributing path from archives in evidence.json.
Helper exceptions stay separate for corresponding-source review. No separate
target linking exception was identified.

The table counts selected or scanned members, distinct upstream excerpts
and members with no selected span. The gaps array names each such member.
A comment match can be just a credit or reference. Check even matched files
for missing grants, incidental matches and unrelated text.

| Target | Members | Upstream | Gaps | Examples requiring follow-up |
| --- | ---: | ---: | ---: | --- |
| bzflag | 733 | 28 | 26 | Unmarked plugins and modeltool, sample BSD plugin, dual-license notice |
| pstoedit | 129 | 122 | 7 | emflib.cpp includes libemf.cpp, plot drivers, plugin exclusions |
| smartdns | 357 | 19 | 12 | Debian proprietary declaration, radix advertising, HPACK tables |
| libnetfilter_cthelper | 17 | 5 | 5 | Linux netfilter and exported headers |
| udns | 23 | 22 | 1 | Generated udns_codes.c |
| autoupnp | 14 | 8 | 6 | BSD wording versus GPL, three headers and three tests |
| ices | 60 | 49 | 4 | resample.c points to resample.h, check Library GPL v2 |
| puf | 18 | 14 | 1 | config.h.in, Apache util_date.c listed in src/Makefile.am |
| hwinfo | 105 | 11 | 96 | hwinfo.c, hardware probes and generated ID provenance |

In a separate scratch check, the seven ebuild patches for bzflag, pstoedit
and ices matched release hashes and Manifest AUX entries. GNU patch -p1
used fuzz 2 on bzflag configure changes. All selected spans remained present
after patching, including in bzfs.cxx and drvpptx.cpp. Offsets and member
hashes describe unpatched archives. Recheck ebuild edits, regenerated files,
assets, tools and actual linked objects and dependencies against captures.

Merge only matching owners with separately reviewed owners and selected
packages for review_notices.py. Copy sources/wave32part12 under its sources
root. Check the private exceptions notes, contact details, alternatives,
source obligations, effective LICENSE and unknown RESTRICT. The integration
test uses synthetic recipes and empty packages and expects two issues per
target. No capture selection, build, publication or approval is implied.
