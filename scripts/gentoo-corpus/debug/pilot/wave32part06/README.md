# Wave 32 part 06 private target evidence

Run from the checkout root with Python 3.11+ and curl. The cache and each
fresh output directory belong in private scratch space outside Git.

```sh
p=scripts/gentoo-corpus/debug/pilot/wave32part06
work=$(mktemp -d)
python3 -B "$p/extract_wave32part06.py" --fetch "$work/cache" "$work/review"
python3 -B "$p/extract_wave32part06.py" "$work/cache" "$work/repeat"
diff -qr "$work/review" "$work/repeat"
python3 -B "$p/test_wave32part06.py" --integration "$work/cache"
```

The nine CPV, archive path, size, SHA-256 and LICENSE tuples come from
kheavey/gentoo-linker-corpus-sources at
`d816a027f196fc4fa25e17e3fa50815deac0e394`, sources.parquet SHA-256
`ced4198fb5053b630111b723e75ce6d7ec3384feeafb0659679c056392441e79`.
The same revision supplies Gentoo MIT and LGPL-2. MIT is a template.
Read the actual grants in libSieve and liboauth. The pinned manifest for
kheavey/gentoo-linker-corpus at
`74401795299e7be1654b8dd0f72a8b41ab0f639e`,
gentoo-debug/recovery-20261230/w001/part-01 supplies GPL-2, GPL-3 and
LGPL-2.1. Pass these as explicit texts. The reviewer's public fallback
pins a different part. Supplemental texts for bundled code go in upstream.

Each inventory_sha256 pins the sorted JSON map of relative member names
to full original byte hashes and selected line ranges, including unmatched
files. Inspect members.json alongside owners.json because the reviewer
prints only basenames. Explicit members override the comment scan.
Ranges are inclusive from line one. An empty lines value flags a gap.
The scan looks for notice markers in C comments in .c, .cc, .C, .h,
.h.in, .l and .y files. It can miss terms or pick up credits without a
grant. Review even matched files. The scope includes optional components
and tests. Build scripts, translations, generated outputs and Gentoo
patch effects need separate checks against real linked inputs.

| Target | Members | Empty | Review focus |
| --- | ---: | ---: | --- |
| psiconv | 64 | 1 | config.h.in, compat/getopt selection and library linking terms |
| libsieve | 53 | 7 | CMU, MIT example, Bison, utility provenance and conflicting LGPL version language |
| dnsmasq | 57 | 1 | Optional dhcp_release6.c lacks a marker. Keep both GPL choices |
| courier-unicode | 53 | 27 | Generated data terms, unicode_wcwidth.c and version wording. AUTHORS excerpt omits mailing address |
| liboauth | 26 | 5 | xmalloc.h, built-in SHA-1, patched OpenSSL 3 build and conditional exception |
| mswatch | 55 | 47 | Mostly unmarked sources, copied Linux headers, Bison exception and scanner |
| cadaver | 155 | 6 | Removed Expat, system vs bundled neon, GNU fallbacks, ncftp and fetchmail credits |
| ndppd | 24 | 0 | Separate nd-proxy target and optional nd-netlink object |
| udpxy | 33 | 2 | sloop_p.c and sloop_s.c, runtime version wording and udpxrec symlink |

Merge only required owners with actual capture and base evidence. Preserve
the wave32part06 subtree under --sources. Verify effective LICENSE, RESTRICT,
ownership, alternatives, exceptions, contact details and corresponding source
before any release decision. The integration fixture uses source licenses
and expects missing selections and unknown RESTRICT for every target.
No owner is approved.
