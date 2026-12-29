# Private target evidence for wave 32 part 02

From the checkout root with Python 3.11+ and curl, use a trusted cache
and fresh output outside Git. Omit `--fetch` for offline runs. Discard
partial output on failure.

```sh
p=scripts/gentoo-corpus/debug/pilot/wave32part02
work=$(mktemp -d)
python3 -B "$p/extract_wave32part02.py" --fetch "$work/cache" "$work/review"
WAVE32PART02_CACHE="$work/cache" python3 -B "$p/test_wave32part02.py"
```

The five source fields in targets.json come from sources.parquet
(SHA-256 ced4198fb5053b630111b723e75ce6d7ec3384feeafb0659679c056392441e79)
in kheavey/gentoo-linker-corpus-sources at
d816a027f196fc4fa25e17e3fa50815deac0e394. The same release supplies
gentoo/licenses/LGPL-2. The other texts use the verified SHA256SUMS of
kheavey/gentoo-linker-corpus at 74401795299e7be1654b8dd0f72a8b41ab0f639e,
gentoo-debug/recovery-20261230/w001/part-01. Extra texts preserve review
options. No version election is implied.

Archive size and SHA-256 are checked before reading regular members.
Each members_sha256 commits to sorted pairs of root-relative name and
full original SHA-256, encoded as compact ASCII JSON including files
with no excerpt. The private inventory.json records each hash, excerpt
path and digest. Explicit members use whole files or one-based inclusive
lines (.L). Other C, C++, header, lexer, parser, XPM and template inputs
listed by EXTENSIONS use matching block comments (.B, zero-based byte
offsets with exclusive end). Both Bison exceptions occur in generated C.
Keep the inventory for path context since the reviewer prints basenames.

| Target | Members checked | No excerpt | Review first |
| --- | ---: | ---: | --- |
| vile | 237 | 181 | MicroEMACS provenance, Spencer conditions, Hoggatt and Vim credits |
| lpairs | 63 | 2 | Blank dynlist holders, intl selection, Bison, Tango assets and fonts |
| chordii | 18 | 3 | Original CHORD terms and Windows getopt variants |
| frox | 45 | 9 | Indexed ssl flag, OpenSSL compatibility, Squid and libiptc |
| libnetfilter_log | 11 | 5 | Compatibility code, kernel header and example-only dedication |
| email | 51 | 19 | dlib, SMTP commands and Trower Base64 provenance |
| balance | 5 | 1 | Header and butils.c coverage under package terms |
| inetutils | 708 | 5 | BSD, ISC, LGPL variants, Bison, whois data and documentation |
| snarf | 21 | 16 | GLib and Alanko code, manual permission and ansi2knr terms |

Inspect empty excerpts and false credit_marker or terms_marker values
first. These keyword checks can miss names, line comments, runtime strings,
generated code and separate grants. Matches can also be incidental or
incomplete. See exceptions in each recipe even where both markers match.
Assets, build tools, patches, changed or regenerated files and installed
dependencies need separate assessment against actual linked inputs.

Merge only selected owners from review/owners.json into private evidence,
preserving the wave32part02 subtree under the reviewer's sources root.
Supply real packages, ownership, effective LICENSE, RESTRICT and base
evidence separately as described in ../../review-notices.md. Check
personal details before any release. The integration test uses index
licenses and empty selections. It expects unknown RESTRICT and no
selected records for each target, with all redistribution flags false.
