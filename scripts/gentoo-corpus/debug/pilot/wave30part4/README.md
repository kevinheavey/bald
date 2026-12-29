# Wave 30 part 4 target notices

From the checkout root, use Python 3.11+ and curl. Keep both cache and
outputs in private scratch storage. Use a fresh output directory each time.

```sh
p=scripts/gentoo-corpus/debug/pilot/wave30part4
work=$(mktemp -d)
python3 -B "$p/extract_wave30part4.py" --fetch "$work/cache" "$work/review"
python3 -B "$p/extract_wave30part4.py" "$work/cache" "$work/repeat"
diff -qr "$work/review" "$work/repeat"
NOTICES4_CACHE="$work/cache" python3 -B "$p/test_wave30part4.py"
```

The two SHA256SUMS pins cover these Hugging Face releases.

* kheavey/gentoo-linker-corpus-sources at
  `d816a027f196fc4fa25e17e3fa50815deac0e394` supplies distfiles, Gentoo
  Manifests, ebuilds, patches and license texts.
* kheavey/gentoo-linker-corpus at
  `74401795299e7be1654b8dd0f72a8b41ab0f639e`, under
  `gentoo-debug/recovery-20261230/w001/part-01`, supplies GPL-2, GPL-3 and
  LGPL-2.1. Explicit texts avoid the reviewer's older public-part pin.

The extractor checks the literal ebuild LICENSE and Gentoo Manifest size,
BLAKE2B and SHA512 for every selected DIST, EBUILD and AUX file. Each
targets.json member is relative to the exact tar root. The empty root
identifies the raw normalizemime distfile. Ranges are inclusive, one-based
lines with original endings. Each upstream item retains its own path even
where bytes repeat. Keep provenance.json privately for input hashes,
member hashes and excerpt locations since staged notices use basenames.

In scratch copies, GNU patch -p1 applied all nine patches in listed order
(UFTP offset -3 lines). Every selected excerpt in those packages remained
present verbatim. The extractor reads pristine inputs. No builds, eclass
transformations or signature checks are performed.

## Coordinator handoff

Match the input pins to the local rebuild recipes before merging matching
owners.json entries under `owners`. Copy the wave30part4 subtree beneath
the shared `--sources` directory. Follow ../../review-notices.md with the
actual recipes, base owners and privately mapped records. Preserve the
private package selections separately. Check effective LICENSE, RESTRICT,
capture digests, response paths, object and archive member ownership,
source availability and privacy including upstream contact details.

The test uses ebuild licenses and empty selections. It expects exactly
unknown RESTRICT and no selected records per target, verifies staged bytes
and warnings, and requires every redistribution flag to remain false.

Read each CPV's exceptions in targets.json. Particular review boundaries
include the following.

* Monit ships Bison and Flex products and requires yacc and lex at build
  time. Compare generated files to p.y and l.l. Review the SIP wording,
  libmonit/THIRDPARTY and the embedded Spdylay grant in Time.c separately.
* NetPipe's Makefile and TECH-NOTES say GPL while COPYING says Library GPL
  v2. Resolve this conflict and check the bundled executable was rebuilt.
* UFTP's section 7 terms in the headers require OpenSSL source for covered
  combinations. The Gentoo token text alone misses this requirement.
* For mawk compare parse.c and parse.h against parse.y. Makefile.in lines
  115–146 describe parser regeneration and the makebits.h and scancode.c
  generators. Obtain actual generated outputs and tool versions privately.
* The scope is target attribution. Platform alternatives include files that
  might never be linked. Check generated configuration, patched build tools,
  dependencies, examples and any additional shipped files independently.
