# Offline Gentoo debug queues

Use Python 3.11+ and one fresh local directory per campaign. The coordinator
supplies remaining exact versions after subtracting published and in-flight
CPVs. Keep the original input and ledger outside Git.

```sh
queue() { python3 scripts/gentoo-corpus/debug/plan.py "$@" --out /tmp/debug29; }
queue plan --csv /tmp/remaining.csv --workers 8
queue claim --worker w001
queue resume --worker w001
queue status --worker w001
```

Use the returned CPV and attempt for exactly one outcome. For example, if
the claim returned dev-libs/sample-2-r1 on its first attempt, use
`queue completed --worker w001 --cpv dev-libs/sample-2-r1 --attempt 1` after
verification, or record a failure and optionally authorize another attempt.

```sh
queue failed --worker w001 --cpv dev-libs/sample-2-r1 --attempt 1
queue retry --worker w001 --cpv dev-libs/sample-2-r1 --attempt 1
queue claim --worker w001
```

Each worker claims serially. SQLite locks serialize mutations on the same
local ledger. A second claim while active fails. After stopping the old
process, resume returns the same active receipt. No timeout steals work.
Claim and resume print JSON null when there is no matching job. Status lists
all attempts by current state (one row per CPV). Retry requeues only a failed
attempt, behind jobs with fewer attempts and then in original priority order.
Completion is terminal. Do not run independent copies of the ledger or use
the static CSVs as live state. One coordinator should own dispatch across hosts.

## Inputs and outputs

Supply a UTF-8 CSV with header
`cpv,cp,links,shipped,seconds,bytes,files,license,restrict,tree_commit`.
Use nonnegative integer counts (files counts source archives), decimal
seconds, and effective LICENSE and RESTRICT strings. Duplicate CPVs fail.
A nonempty tree must match the Gentoo tree of the pinned sources.
The manifest records the public corpus and source commits, tree, counts and
SHA-256 of each static CSV. All CSVs retain the input schema.

* `restricted.csv` takes precedence for missing licenses or restrictions
  beyond test. The debug shard `gentoo-debug/recovery-20261229-b/w001/part-01`
  includes test-restricted recipes. This screen does not grant redistribution rights.
* `source-gaps.csv` holds missing tree, zero or blank archive count or bytes.
  Check configurations.parquet before recovery. Some recipes need no archives.
* `w001.csv` and peers rank shipped links per second first, then other links
  per second, with a one-second floor. Ties favor more useful links, more total
  links, fewer bytes and lexical CPV. Assign each to the least loaded worker
  by estimated seconds, breaking ties by worker name.

The offline planner trusts the supplied inventory. It does not fetch or
verify archives, run captures or infer completion from public replay evidence.
Run `python3 scripts/gentoo-corpus/debug/test_queue_plan.py` for local tests.

For the debug production workflow, [select_debug.py](select_debug.py)
supplies the exact inventory revision to the planner. For manual planning
use `--revision` with that full dataset commit. The original default is
retained for older ledgers. Every receipt uses the revision bound to the
ledger's manifest. See the [runbook](README.md) for dispatch and recovery.
