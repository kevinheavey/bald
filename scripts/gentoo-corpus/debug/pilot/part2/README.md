# Pilot2 target notice evidence

Run from the repository root with Python 3.11+ and curl. Use a private
scratch directory outside Git. Each output directory must be new.

```sh
p=scripts/gentoo-corpus/debug/pilot/part2
work=$(mktemp -d)
python3 "$p/extract.py" --fetch "$work/cache" "$work/review"
python3 "$p/extract.py" "$work/cache" "$work/repeat"
diff -qr "$work/review" "$work/repeat"
```

The cache follows kheavey/gentoo-linker-corpus-sources at
`d816a027f196fc4fa25e17e3fa50815deac0e394`. Its part/ subtree follows
kheavey/gentoo-linker-corpus at `ccdc15369331c3f30017552b19ee2e2250848f6e`,
`gentoo-debug/recovery-20261229-b/w001/part-01`. Both SHA256SUMS files
are digest-pinned. The public part supplies generic GPL-2, LGPL-2.1 and
BSD texts and illustrates the notice format (see LICENSES.md, recipes.json
and notices/app-text__tree-2.2.1.txt). Its targets differ from this shard.

targets.json selects exact members. A suffix after a colon denotes inclusive
one-based lines. Excerpts preserve original bytes including line endings.
The extractor verifies release SHA-256, Gentoo Manifest size, BLAKE2B and
SHA512 for the archive and ebuild, and the literal ebuild LICENSE. It reads
selected regular members without unpacking the archive to disk. No signature
verification or build is performed.

Ranges refer to the unpatched archives. In a separate scratch check, all
eight ebuild PATCHES entries matched the release and Manifest. After applying
them in order with GNU patch -p1 (fuzz 1 on logrotate ignore-hidden), all
37 selections remained byte-identical. The logrotate.c banner moved from
3254-3258 to 3267-3271 after the tests-selinux patch.

## Coordinator handoff

Compare review/evidence.json archives against actual recipe filenames,
sizes and SHA-256. Merge only matching owners into the private evidence
alongside the coordinator's packages and other owners. Copy review/sources/pilot2
under the shared --sources root. Check effective LICENSE and RESTRICT from
actual recipes. Absent RESTRICT stays unknown. Keep both alternatives and
inspect every exceptions entry before making any selection. Generic BSD
contains placeholders, so retain the actual MEI header. No standalone
linking exception was identified. Review generated inputs and patches against
the captured configuration separately. Base notices and approvals are outside
this fragment.

## Reproduce the compatibility test

```sh
git fetch origin refs/heads/codex/ready/corpus/Gentoo29Notices
tip=1a898be2fc61bfbd59a95183ca2f73542eb6def7
git archive "$tip" scripts/gentoo-corpus/debug | tar -x -C "$work"
PILOT2_CACHE="$work/cache" PYTHONPATH="$work/scripts/gentoo-corpus/debug" \
  python3 -B "$p/test_pilot2.py" -v
```

The test checks the full evidence digest and passes the files through
review_notices.py using minimal recipe fixtures. It expects six missing
capture selections and six unknown RESTRICT values. Any other issue fails.
