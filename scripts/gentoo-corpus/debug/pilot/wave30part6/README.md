# Wave 30 part 6 target notices

From the repository root use Python 3.11+ and curl. Keep all output private
and outside Git. Each extraction needs a new output directory.

```sh
p=scripts/gentoo-corpus/debug/pilot/wave30part6
work=$(mktemp -d)
python3 -B "$p/extract_wave30part6.py" --fetch "$work/cache" "$work/review"
python3 -B "$p/extract_wave30part6.py" "$work/cache" "$work/repeat"
diff -qr "$work/review" "$work/repeat"
WAVE30PART6_CACHE="$work/cache" python3 -B "$p/test_wave30part6.py" -v
```

The eleven tuples in targets.json match cpv, file, size, sha256 and license
in kheavey/gentoo-linker-corpus-sources at
`d816a027f196fc4fa25e17e3fa50815deac0e394`, sources.parquet SHA-256
`ced4198fb5053b630111b723e75ce6d7ec3384feeafb0659679c056392441e79`.
Pilot 2 helpers verify the pinned checksum lists, release bytes, Gentoo
Manifest EBUILD and DIST sizes, BLAKE2B and SHA512. LICENSE is checked
literally. Generic BSD, GPL-2, GPL-3 and LGPL-2.1 come from
kheavey/gentoo-linker-corpus at `74401795299e7be1654b8dd0f72a8b41ab0f639e`,
gentoo-debug/recovery-20261230/w001/part-01. Artistic, BSD-2, GPL-1 and
LGPL-2 come from gentoo/licenses in the sources snapshot. Keep alternatives
and actual grants alongside templates. The reviewer pins a different public
part, so use the supplied local texts and omit --public-part.

Each members key selects all bytes or space-separated inclusive one-based
line ranges for each listed file under root. Keep evidence.json private.
Its archives map binds every original member path and full SHA-256 to excerpt
digests. Follow these into owners[cpv].upstream for paths relative to
review/sources. Identical excerpts share one file per owner. The combined
notice prints basenames only. The integration test re-reads 638 members,
checks 656 selections and 499 distinct per-owner excerpts, and compares
the complete staged notices. Synthetic recipes intentionally leave 11
unknown RESTRICT and 11 missing selection issues. All owners stay drafts.

## Coordinator review

Compare archive identities and effective LICENSE with private recipes.
Copy review/sources/wave30part6 under the shared sources root. Merge only
matching owners with separately verified base and installed owners. Supply
actual RESTRICT and the private capture selections and input_owners per
[review-notices.md](../../review-notices.md). The empty packages map selects
nothing. Review every target's review field in targets.json, including
version choices, exceptions and linked dependencies. Check contact details,
original encodings and which notices belong in the final attribution.

In scratch, Gentoo Manifest AUX checks and patch -p1 --fuzz=0 succeeded
for sud (fix-build-system, use-system-queue, c23 in order), yasm
(fix-modern-c, including offset hunks) and libelf (build). All selected
ranges matched at the original positions after patching. The extractor
reads the original archives. Exclude sud/queue.h from linked attribution
if removed as in src_prepare. Recheck any regenerated scanner and parser.

Additional limits on the selections follow.

* For jupp compare builtins.c lines 1–9 with jupprc and check X11 wcwidth
  provenance. For Yasm check frontends/yasm/Makefile.inc lines 13–19,
  libyasm/inttree.c without a local grant and the enabled NASM modules.
  The release includes generated x86 tables. The ebuild runs the Python
  generator only for live builds.
* Confirm generated headers and platform choices with the configured tree.
  Check unmarked psftools winfonts helpers and libmnl include/linux headers.
  Separate lksctp-tools test sources from installed objects. Its bindx_test.c
  credit contains non-UTF-8 bytes. Pen's COPYING exception refers to
  individual file conditions absent from the inspected C headers.
* Vrrpd's Makefile lists vrrpd.o, libnetlink.o and ipaddr.o for vrrpd and
  atropos.o separately. Verify against the actual links. Seedfiles' Meson
  version discrepancy needs reconciliation against the build record.

No capture, binary membership, signature, base-owner or redistribution
determination is made here. Review patch and build-helper grants, complete
corresponding source, installation and relinking obligations separately.
