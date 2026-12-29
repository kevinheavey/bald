# Wave 32 part 01 private target notices

Run from the checkout root with Python 3.11+ and PyArrow. Use trusted private
scratch space outside Git. Omit `--fetch` for an offline run with a populated
sources.py cache. Each extraction requires a new output directory.

```sh
p=scripts/gentoo-corpus/debug/pilot/wave32part01
work=$(mktemp -d)
python3 -B "$p/extract.py" --fetch "$work/cache" "$work/review"
python3 -B "$p/test_wave32part01.py" "$work/cache"
```

The nine targets use kheavey/gentoo-linker-corpus-sources at
`d816a027f196fc4fa25e17e3fa50815deac0e394`. Release verifies the checksum
manifest, both indexes, ebuilds, package Manifests, distfiles and Gentoo
texts. The extractor checks the single indexed configuration, source row,
literal LICENSE and DIST size, BLAKE2B and SHA512. It reads regular members
without unpacking to disk. Each members_sha256 pins the SHA-256 of Python
`json.dumps(hashes, sort_keys=True).encode()` mapping root-relative names
to full original SHA-256 hex digests. Range keys are inclusive one-based
lines or all. Spaces separate ranges and filenames. Original bytes and
line endings are preserved.

The public kheavey/gentoo-linker-corpus pilot at
`74401795299e7be1654b8dd0f72a8b41ab0f639e`,
`gentoo-debug/recovery-20261230/w001/part-01`, covers fetchlog and genromfs.
Its SHA256SUMS digest is
`a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd`.
The GPL-2, GPL-3 and LGPL-2.1 notices match the Gentoo texts byte for byte.
Use local texts here because review_notices.py pins a different public part.

Keep members.json private. It records each selected member digest and lists
unselected regular C/C++ sources, headers, header templates and lex files by
suffix, including tests and unused components. This is a review queue.
Selection can mean only an author credit or a warning about bundled code.
For example, check Transcend/game/Makefile.all and actual dependencies before
assigning minorGems files. For Courier check the Gentoo Makefile patch and
the gdbm selection, especially loginexec.c, maildirkwtest2.c, maildirmake2.c
and rfc822_2047.h without individual notices. Check every exceptions entry
in targets.json, including the file-specific Axel and Courier permissions.

Merge only reviewed owner entries from owners.json and retain sources/
as the reviewer's source root. The empty packages map selects no records.
The test uses synthetic effective LICENSE rows and expects missing records
and unknown RESTRICT for every CPV. Obtain both from real captures. Verify
patches, generated inputs, linked members, installed owners, contacts,
source obligations and build scripts separately. No approvals are supplied.
