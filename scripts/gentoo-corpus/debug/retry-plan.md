# Offline debug retry cohorts

Use Python 3.11+ and DuckDB (tested with 2.0.1). In a private directory
outside Git place the following files by basename. The planner checks
each SHA-256 before reading metadata.

* From kheavey/gentoo-linker-corpus at
  `74401795299e7be1654b8dd0f72a8b41ab0f639e` take root packages.parquet,
  invocations.parquet, runtime.parquet and objects.parquet, plus recipes.json
  from gentoo-debug/recovery-20261230/w001/part-01. Use the uncompressed
  base.tar identified by that pilot's provenance.json. Stream the member
  `856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843.zst`
  from data/pack-00004.tar through `zstd -dc --long=27`. No filesystem
  extraction of the base is needed.
* From kheavey/gentoo-linker-corpus-sources at
  `d816a027f196fc4fa25e17e3fa50815deac0e394` take configurations.parquet
  and sources.parquet.

From this directory run

```sh
python3 retry_plan.py /tmp/release sci-libs/btf-1.2.6 sci-libs/ldl-2.2.6-r1 > /tmp/cohorts.json
python3 -B test_retry_plan.py
RETRY_PLAN_RELEASE=/tmp/release python3 -B test_retry_plan.py
```

Pass exact outstanding CPVs from the coordinator. Omitting them scans all
release packages for exploration. Only the named pilot is subtracted
automatically. Check other shards, exclusions and active claims separately.
No claims or changes to queues occur.

The JSON lists excluded CPVs with the first applicable reason. Candidates
require successful resolution and build, a license, at most test restrictions,
successful full-build shipped links and a matching enabled USE set with all
configured files indexed (including valid empty lists). This is a coarse
screen. Check redistribution terms separately.

Each cohort shares the same extra installed snapshot. Remove self and
subtract the 304 base records by CPV, sorted USE set, SLOT, BINPKGMD5 and
BUILD_TIME. This includes build tools and incidental installed packages.
It cannot infer minimal requirements, removal of base packages, conflict
resolution or source build order. Dependency integers index the zero-based
dependencies array. Each binary pair gives its evidence type and object
SHA-256 for lookup in objects. Verify bytes and compatibility before use.

1. Base cohorts need no extra records.
2. Binary cohorts have runtime dependency evidence for each matching
   installed identity in at least one release job.
3. Review cohorts rely on indexed source configurations or alternative
   binaries with matching CPV and USE (other builds, target packages or
   declared substitutions). Sources can require further dependencies.
4. Blocked cohorts have at least one missing dependency. Inspect each
   referenced record with status missing. An absent index entry says
   nothing about availability outside the pinned releases.

Within each tier prefer larger cohorts, then more shipped links, fewer
dependencies, more reuse across other targets (shared sums those counts
per dependency), then first target CPV. Targets rank by descending shipped
links, lower release seconds then CPV. Counts indicate potential, without
checking debug eligibility, distinct outputs, package archives or replay.

The full scan groups BTF, LDL and CXSparse on suitesparseconfig-5.4.0.
The 27-target libpcap-1.11.0 cohort accounts for 46 shipped links. The
55-target cohort including yara-x-1.19.0 lacks eselect-rust-20210703,
rust-bin-1.99.1 and lsb-release-3.3.
