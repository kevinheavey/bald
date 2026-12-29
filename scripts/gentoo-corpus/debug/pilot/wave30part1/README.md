# Wave 30 part 1 target attribution

Run from the checkout root with Python 3.11+ and curl. Use private scratch
outside Git. The cache is the revision directory used by debug/sources.py.

```sh
p=scripts/gentoo-corpus/debug/pilot/wave30part1
scratch=$(mktemp -d)
export WAVE30PART1_CACHE="$scratch/d816a027f196fc4fa25e17e3fa50815deac0e394"
python3 -B "$p/extract_wave30.py" "$WAVE30PART1_CACHE" "$scratch/first" --fetch
python3 -B "$p/extract_wave30.py" "$WAVE30PART1_CACHE" "$scratch/second"
diff -qr "$scratch/first" "$scratch/second"
python3 -B "$p/test_wave30part1.py"
```

The eleven CPV, file, size, SHA-256 and LICENSE tuples match sources.parquet
in [the source release](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394).
Both release checksum lists are pinned. Pilot 2 checks SHA-256 on every
read and Manifest sizes, BLAKE2B and SHA512 for DIST, EBUILD and AUX.
The [public pilot](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01)
supplies GPL-2, GPL-3 and LGPL-2.1 texts only. Other texts come from
gentoo/licenses. Additional texts are candidates for review.

provenance.json identifies 2,157 regular members by original name and
SHA-256, and records recipe, Manifest and available auxiliary hashes.
Each of 806 selections maps to one of 639 distinct per-package excerpts.
Pilot 3 ranges count from one, inclusive, with original bytes and endings.
Whole files use all. Explicit spans supplement the first matching block
comment starting within five lines of C, header, header template and .S
members. Identical bytes share the first output path within a CPV.
Use the member field for all origins, including duplicate banners.
Selection includes potential replacements, other architectures and build
tools. It cannot prove inclusion or find every embedded notice.

## Coordinator handoff

Merge only matching owners from first/owners.json, keep first/sources/
paths intact under the combined sources root and supply installed owners
and private packages separately per ../../review-notices.md. Omit
--public-part because review_notices.py pins a different release.
Compare effective LICENSE, RESTRICT, USE, patch selection and generated
bytes with the private builds. Resolve every input and response path,
archive constituent and corresponding source obligation. Review contact
details before staging. No capture assignments or restrictions are inferred.
Synthetic review expects exactly two issues per target, unknown RESTRICT
and no selected records. All redistribution flags must remain false.

## Specific gaps

- **authbind** Match authbind.c, helper.c and libauthbind.c to separate
  outputs. Check the flags patch and 1998 headers against 1998,2012 Debian credit.
- **sysrqd** Preserve the June 1991 v2-only grant. Compare both patches
  and keep init and service files separate from daemon code.
- **nano** Retain src/files.c lines 2401–2413 for BusyBox cmdedit.
  Check configured gnulib objects, revision.h and Unicode 17 generated
  tables against gen-uni-tables.c and data terms. Resolve Lesser v2 wording
  in lib/_Noreturn.h against the v2.1+ expression. Manual alternatives
  apply to documentation. Verify regenerated Autoconf and Automake helpers.
- **ffcall** Trace ABI selection through avcall, vacall, callback and
  trampoline, including x86_64 C, Linux .s, macro .S and common/asm-x86_64.sh.
  Check gnulib Lesser v2 versus 2.1, elibtoolize and generated libtool
  against configure lines 40590–40613. Helper exceptions grant no evidence
  of a general linking exception.
- **0verkill** COPYING points to SOPYING but doc/COPYING contains GPLv2.
  Check IBM getopt.h versus getopt.c use, Beer-Ware md5hl and public-domain
  md5. Recover the precise zlib.h referenced by modified crc32.c before
  relying on the generic ZLIB text. Verify table generation and patches.
- **bbtools** Hold for an upstream grant. The ZIP lacks license terms for
  the tools and shared BITS.CPP and BITS.H. bbainfo.cpp says bbVINFO.
  Trace case renames, CRLF conversion and Gentoo Makefile changes.
- **librsync** Compare LGPL-2.1 with later-version headers and assess
  relinking. Resolve BLAKE2 CC0 in README versus three alternatives in
  src/blake2. Verify CMake config.h, selected checksums and rdiff.
- **pfqueue** Check README v2-or-later, backend modules, frontends and
  libpfq. Compare patched eautoreconf outputs with shipped install-sh,
  ltmain.sh and configure lines 13139–13162 before relying on exceptions.
- **mstpd** Makefile.am lists hmac_md5.c for mstpd. Preserve RSA naming,
  derivative identification and retention terms. Review netlink, IEEE
  state machines, broadcom_xstrata selection and separate mstpctl inputs.
- **pimpd** Reconcile README and Debian credits with the daemon's extended
  date range and v2-or-later wording. Verify the single-source build.
- **whois** Match Makefile lines 91–113 to changelog and list inputs,
  generated version and registry headers. Resolve make_ip6_del.pl without
  the sibling SPDX line and shipped ip_del_recovered.h separately. Check
  utils.c Russell/IBM credits, optional recoding and mkpasswd linkage.
