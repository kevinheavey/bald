# Pilot1 target notice evidence

From the repository root with Python 3.11+ and curl, use a fresh private output directory.

```sh
p=scripts/gentoo-corpus/debug/pilot/part1
python3 "$p/extract.py" /tmp/pilot1-evidence
python3 "$p/test_pilot1.py"
```

The default streams downloads into memory without storing archives. For offline
use pass `--mirror DIR` to extract.py or set `PILOT1_MIRROR=DIR` for tests.
Use the original paths from [the source snapshot](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394)
for SHA256SUMS, six distfiles, exact ebuilds, package Manifests and
gentoo/licenses/{GPL-2,Apache-1.0,BSD-2,LGPL-2}. The six CPV/path/hash/license
tuples in targets.json were checked against sources.parquet. The extractor
pins SHA256SUMS, checks every download and compares DIST sizes, BLAKE2B
and SHA512. Member ranges are inclusive, one-based, retaining original
bytes and line endings. Null selects the whole member.

Use the `owners` map from owners.json and the matching `sources/` tree
with Gentoo29Notices. Combine only selected CPVs with separately reviewed
owners and supply the coordinator's packages map. The empty map selects
nothing. Compare effective LICENSE and RESTRICT against captures. No
RESTRICT value is inferred from an absent ebuild assignment. Check patches,
generated files, actual linked members and contact details before staging.
The exceptions arrays are private questions, never determinations.

To test the interface from a checkout with the sibling commit available,
export just its reviewer to scratch. The test expects unresolved capture
and restriction issues for all six synthetic recipe rows.

```sh
scratch=$(mktemp -d)
rev=1a898be2fc61bfbd59a95183ca2f73542eb6def7
git show "$rev:scripts/gentoo-corpus/debug/review_notices.py" > "$scratch/review_notices.py"
PYTHONPATH="$scratch" PILOT1_REVIEW=1 python3 "$p/test_pilot1.py"
```

[Public part-01](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/ccdc15369331c3f30017552b19ee2e2250848f6e/gentoo-debug/recovery-20261229-b/w001/part-01)
has different targets. Its LICENSES.md and licenses.parquet retain Gentoo
expressions, with package attribution in notices/category__PF.txt and
shared token texts. GPL-2 matches byte-for-byte. Apache-1.0, BSD-2 and
LGPL-2 need separate texts supplied here. Keep the actual upstream terms
alongside generic templates.

Scope is link inputs. The manual and script excerpts clarify package-level
wording. Review cronolog src/Makefile.am and lib/Makefile.am for cronotest,
getopt and configured replacements. No special linking grant was identified.
For source redistribution separately check chrpath build-helper Autoconf
exceptions (config.guess and config.sub lines 20–25, depcomp 23–26,
missing 25–28), both install-sh grants and regenerated autotools files.
Cronolog's src/cronosplit.in and doc/cronolog.texi have their own notices.
These build, script and documentation terms do not establish terms for C objects.
