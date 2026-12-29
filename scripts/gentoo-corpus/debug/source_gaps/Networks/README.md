# Recover Networks source rows

Use Python 3.11+, PyArrow and curl from the repository root. Choose a trusted
scratch cache and a fresh output path outside Git.

```sh
dir=scripts/gentoo-corpus/debug/source_gaps/Networks
python3 -B "$dir/test_networks.py"
python3 -B "$dir/resolve.py" --cache /tmp/net-cache --out /tmp/net-stage
```

The resolver takes distinct root invocation CPVs from kheavey/gentoo-linker-corpus
at 74401795299e7be1654b8dd0f72a8b41ab0f639e. It subtracts CPVs with any zero
exit across 399 debug invocation tables, then exact sources.parquet CPVs from
kheavey/gentoo-linker-corpus-sources at d816a027f196fc4fa25e17e3fa50815deac0e394.
The resulting gaps are 61 of 174 net-libs, 11 of 39 net-dns and 10 of 42
net-mail. None of these categories had successful debug rows.

The file selection applies only to the hashed package flags and reviewed
recipes at Gentoo 57dec8dc002a965c647f8d7acd4ffb459e7a31fc. Recheck SRC_URI
and inherited downloads before changing pins. For example, djbdns enables
ipv6, libnet disables man and needs prebuilt docs, gRPC disables test and
quiche uses its literal 259-crate set. The resolver checks the selected
tree paths and bytes before requesting distfiles. It never evaluates shell
code. It screens package restrictions and literal recipe assignments for
fetch, mirror and bindist. This static screen cannot establish redistribution
rights. An HTTP 401, 403 or 451 ends retries for that file.

An indexed basename supplies a candidate requiring the indexed SHA-256.
Gentoo mirrors use the hashed filename layout. Every file must match the
target Manifest size, BLAKE2B and SHA512. Only complete sets enter the
aggregate and per-CPV sources.parquet tables. Their six columns match
gentoo-debug/recovery-20261230/w001/part-01. As in debug/sources.py, each
local stage includes tree/, build/distfiles/ and recipe.json. The revision
identifies Gentoo and the reconstructed configuration uses bare filenames.
Shared eclasses and profiles remain external. Staging does not test builds.

Exit zero means all CPVs staged. On failure inspect report.json for missing,
partial or restricted downloads. An integrity failure in the inputs stops
the run before a report. Use a fresh cache to retry corrupt cached files.
