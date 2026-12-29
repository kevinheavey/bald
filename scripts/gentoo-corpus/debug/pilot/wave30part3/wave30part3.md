# Wave 30 part 3 target drafts

Run from the checkout root with Python 3.11+ and curl. Keep all outputs
private. Omit --fetch for subsequent runs with a new output path.

```sh
p=scripts/gentoo-corpus/debug/pilot/wave30part3
work=$(mktemp -d)
python3 -B "$p/extract_wave30part3.py" --fetch "$work/cache" "$work/draft"
WAVE30_CACHE="$work/cache" python3 -B "$p/test_wave30part3.py"
```

The eleven targets match cpv, file, license and SHA-256 in
kheavey/gentoo-linker-corpus-sources at
d816a027f196fc4fa25e17e3fa50815deac0e394, sources.parquet SHA-256
ced4198fb5053b630111b723e75ce6d7ec3384feeafb0659679c056392441e79.
Archive sizes also matched that index. The script uses pilot part 2's
pinned SHA256SUMS and verifies Gentoo Manifest size, BLAKE2B and SHA512
for each DIST used, exact EBUILD and package AUX files. These include
patches and init scripts whether or not installed. No patches are applied.

The five common Gentoo license texts match the pinned SHA256SUMS of
kheavey/gentoo-linker-corpus at 74401795299e7be1654b8dd0f72a8b41ab0f639e,
gentoo-debug/recovery-20261230/w001/part-01. The source snapshot supplies
unicode too. Use explicit texts because review_notices.py pins an older
public part. Leave --public-part unset for this check.

Merge selected owners from draft/owners.json into the coordinator's
private evidence and preserve draft/sources/wave30part3 under --sources.
Keep provenance beside the draft. Each excerpt SHA-256 joins to one
upstream item per owner. Identical bytes share the first basename.
Member paths include the archive root or start with gentoo/ for AUX.
Ranges count original lines from one through both endpoints. The generators
map records additional hashes for parser headers, grammars, scanners'
inputs, gengetopt options and table generators.

The test repeats the extraction, checks every origin and compares the
reviewer's staged bytes. Synthetic recipes supply LICENSE alone. Expect
exit 1 from the reviewer with unknown RESTRICT and no selected records
for each target. No ownership of actual inputs is asserted.

Read each review field in targets.json before merging. The scan selects
named documents, explicit ranges and marked comment blocks in source,
headers, assembly, grammars and man pages. This broad draft includes
optional components, examples, other platforms and build tools. Inspect
non-UTF-8 bytes, embedded contact details and incidental code in comments.
Check for missed inline notices, build-time changes and generated outputs
against the prepared source tree. Determine applicable grants, exceptions,
corresponding source and relinking duties separately. In particular, trace
the PJProject third-party libraries and Dibbler parser variants to actual
objects before narrowing the notices. Preserve the exact BSD clauses and
Unicode versions alongside generic texts.

Only the coordinator can reconcile effective LICENSE, RESTRICT, USE,
selected record digests, response paths, linked archive members, installed
dependencies and base owners with private captures. Keep all entries
unapproved pending that review.
