# Assemble reviewed debug attachments

Use Python 3.11+, pyarrow >=17 and zstandard >=0.22. Work offline with
immutable local inputs. First follow [metadata review](review-metadata.md)
and [notice review](review-notices.md) for exactly the same selection.
Use the owners list form for metadata selection. Keep both hash records
and all private evidence outside staging. Inspect all public bytes, source
obligations, draft warnings and exception terms before running this step.
The assembler trusts those reviews and their hash records. It cannot tell
whether supplied attribution and license texts are complete or public-safe.

```sh
cd scripts/gentoo-corpus/debug
python3 assemble_metadata.py --metadata reviewed --metadata-files metadata-files.json \
  --notices notice-stage --draft private-draft.json --out assembled \
  >assembled-files.json
```

Use a fresh destination and check exit status before using stdout. The
optional `--public-build-note` goes verbatim into public provenance. Use it
to document verified campaign overrides, such as the pilot's fetchlog
MAKEFLAGS setting. Keep the original metadata hash map, provenance and
draft for audit. Assembly checks the template revision and build hashes
before writing the validator's exact provenance fields. Effective target
CFLAGS and CXXFLAGS must each include -g, exclude -g0 and have -O0 as
their only optimization option. Recapture incompatible builds. The original
recipes, build files, tools and all notice bytes retain their digests.
LICENSES.md gains the tree pin and literal alternative rows below the
escaped Markdown table.

Stdout maps public attachment paths to final SHA-256 values. Assembly
requires a clean mechanical draft with redistribution still false. It
creates no approvals and performs no host scan, replay or upload. Keep
private decisions separate. Follow [packaging](pack-contract.md) and
run validate.py on the completed shard.

## Checks

Run `python3 test_assemble_metadata.py`. For the optional offline round trip
also install GNU readelf and set these paths before running the same test.

* `ASSEMBLY_PILOT` points to the complete gentoo-debug/recovery-20261230/w001/part-01
  from kheavey/gentoo-linker-corpus at 74401795299e7be1654b8dd0f72a8b41ab0f639e.
* `ASSEMBLY_TEMPLATE` and `ASSEMBLY_SOURCES` point to the template directory
  and pinned sources.parquet described in review-metadata.md.
* `ASSEMBLY_TREE` points to the extracted pinned Gentoo tree. Only files
  named by the pilot recipes are needed.

The test validates the original manifest and shard, reconstructs temporary
test records from public rows, runs both reviewers and compares every notice
digest. It validates a temporary shard with the assembled attachments and
a regenerated manifest. Synthetic capture timing and restriction fields
serve only to exercise the interfaces. This cannot reproduce private review,
establish redistribution rights or verify a fresh build or link.
