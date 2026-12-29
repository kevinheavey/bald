# Gentoo debug inventory

Run from the repository root with Python 3.11+ and DuckDB (tested with 2.0.1).
Use separate cache and output directories outside Git.

```sh
python3 scripts/gentoo-corpus/debug/inventory.py \
  --revision ccdc15369331c3f30017552b19ee2e2250848f6e \
  --sources-revision d816a027f196fc4fa25e17e3fa50815deac0e394 \
  --cache /tmp/gentoo-index --out /tmp/gentoo-gap
python3 scripts/gentoo-corpus/debug/test_inventory_coverage.py
```

The first run reads anonymous Hugging Face tree pages and LFS Parquet indexes
only. Add `--offline` to reuse the saved manifest and verify all cached file
sizes and digests without network access. A missing shard fails the run.

* `gap.txt` and `queue.jsonl` contain the same sorted exact CPVs, one per
  line. These are all release invocation CPVs absent from every debug
  invocation index. This includes probe-only release packages. A CPV with
  partial debug coverage stays out of this queue.
* `coverage.jsonl` uses the same schema for the union, including debug-only
  CPVs. Each record gives the CPV, source status, debug shard directories,
  role histograms, and matched counts. The role histograms include failures.
* `summary.json` gives revisions, totals and gaps. Matches require successful
  exits and the same CPV and normalized output path relative to the recorded
  working directory. They exclude configure-probe roles and /dev/null.
  Each metric independently pairs at most the smaller multiplicity.
  Matched roles also require equal published role labels. Shipped path
  candidates allow other non-probe debug roles for a shipped release link.
  Only shipped-to-shipped matches reduce the shipped gap. Paths are evidence
  of a corresponding target, not proof of installation or replay.
* `duplicates.json` lists duplicate case IDs, IDs shared across configurations,
  CPVs in multiple shards and repeated successful non-probe debug output
  paths. Different cases can legitimately write the same path. Count a case
  once per configuration and reject inconsistent identities within it.

Source status compares exact CPVs in configurations.parquet and sources.parquet.
`indexed` means at least one configuration has all required files indexed.
`no-distfiles` has an empty requirement and no archive rows. Other statuses
are `incomplete`, `archives-only` and `unindexed`. These describe metadata
only. An absent source entry says nothing about upstream availability.
