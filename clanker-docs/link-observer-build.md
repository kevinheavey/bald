# Observing a static ELF invocation

The [history runner](../verification/link_observed.py) builds an instrumented
`ld.lld` for the Linux x86-64 static fixtures. It records what the warm
invocation actually passed to its backend, down to the bytes sent to
preparation on a full expansion. The fresh comparison uses the ordinary
`bald-elf` executable. This complements the [input probe](link-inputs.md),
which expands the command separately with an empty cache.

## Build and scope

[The builder](../verification/link_observed_build.py) obtains the compiled
libraries and dependency directories of the locked, no-default-features
Cargo build. Where a dependency occurs twice, it requires a unique
artifact suffix in the runtime consumer's Rust metadata. It copies eleven
source directories to temporary storage, inserts observers into their
`lib.rs` files, and recompiles those crates and every dependent in the
ELF build graph in dependency order with rustc. The driver gains access to the script expression
type so the observer can inspect a constant assignment. No production
file is edited.

[The insertions](../verification/link_observe.py) require a unique source
anchor at every observation point. Twelve controls remove or duplicate
one anchor in each of the driver, runtime, relink, outcome and two archive
crates. Calls keep their original operands. Result observers
borrow values through `inspect`, `inspect_err` or a shared reference before
the caller consumes them. Input records go to temporary files and
`BALD_OBS` lines on standard error.

| Crate | Observations |
| --- | --- |
| `bald-native-runtime` | Expanded arguments, backend status, use of the cached dependency path, dependency ledger, completion and commit results |
| `bald-elf-driver` | Parsed GC and assignment values, script and direct paths, fast return, full input bytes and names, preparation result, file selection, full finish result |
| `bald-elf-relink` | Plan verdict and the results of any lazy, replacement and ordinary fast completion calls reached |
| `bald-link-outcome` | Side reports, dependency file, publication and rollback results, fast or cold abandonment branch |
| `bald-resolve-extract-pipeline` | Ordered extraction callbacks and their file and symbol causes on the [diagnostic runs](link-discovery.md) |
| `bald-elf-archive-prepare` | Final archive member order, including selections that bypass the diagnostic queue |
| `bald-elf-replace-moves` | [Requests, readers, charges and adoption rounds](link-rounds.md) |
| `bald-elf-replace-plan` | [Unpinned allocation requests, cursor state and results](link-rooms.md), [pins and ICF decisions](link-ownership.md) |
| `bald-elf-replace-relink` and `bald-elf-replace-again` | [Mapped write requests and pre-store files](link-rollback.md#real-replacement-queues) |
| `bald-elf-replace-spans` | Ordered free rooms and cached misses for the requested kinds |

The observed arguments omit the program name. The protocol requires the
fixture's whitespace-free tokens, direct paths, ordinary relocatables,
short archive names and optional constant assignment. The dependency
ledger may be empty when reporting is disabled. It is separate from the
[cache dependency records](link-dependencies.md).

## Evidence from the same run

Before preparation, the driver snapshots all raw objects and archive
members, including unselected members. After preparation it walks
`PreparedLink.files` and `file_indices` together, checks every name and
byte sequence against the indexed raw input, and emits the zero-based
indices in backend order. The [materializer](../crates/bald-input-materialize/src/lib.rs)
enumerates the inputs before filtering for liveness. Script assignments
do not occupy a file ordinal. The indices describe the resulting file
order, without claiming a chronology for the internal extraction queue.

In a default 109-command run, 67 commands reached preparation with
330 raw units, including eight archive members. Two failed in the full
finish call. The other 42 commands returned successfully from a fast
call, including 22 replacement successes. Fast paths report parsed
arguments and handoffs. They supply no full expansion that could be
checked against newly read raw bytes.

A separate [growing table](link-rounds.md) adds a full link with five
objects and three replacements. Together the 113 commands supplied 335
raw units in 68 full preparations and completed 45 fast links. The
[allocator replay](link-rooms.md) checks 159 decisions across these runs.

The [late failure checks](../verification/link_observe_failures.py)
repeat the five [dependency file failures](link-transaction.md). Each
requires the exact observed event sequence. The backend and side reports
succeeded, writing the dependency file failed, completion returned an
error and rollback succeeded. The invocation reached neither the final
publication in `complete_link` nor transaction commit. A fast service
may already have published earlier. The checks compare the abandonment
branch with both command keys on disk and inspect the old executable.
The null and busy full trials preserved the old bytes. Three withdrawals
left no file.

## Checking the stream

The [Lean recognizer](../verification/LinkObserved.lean) accepts a complete
stream only when it matches a supported path, including the precise
sequence of return values. It constructs a [Pipeline.Calls](link-pipeline.md)
witness for each path. The ordered file ordinals must agree with the
selected objects in file order, excluding the synthetic absolute definition.
The successful paths require both the cache evidence and executable
certificate. On rejection, `refusal` requires evidence of invalid resolution
and equal before and after bytes as well as the rollback path.

The [replay](../verification/LinkObservedReplay.lean) also tries dropped
events, invalid routes and configuration, reordered units, altered
selection and failed publication. The ordinary and observed histories
must match on arguments, input bytes, route statistics, dependency notes
and both output snapshots at each revision.

## Reproduction and trust

Use the toolchain and executable temporary filesystem described in
[the certificate report](link-certificate.md#limits-and-reproduction).
With compiled Lean modules on `LEAN_PATH` and the default [history manifest](link-history.md#reproduction), run

```sh
TMPDIR=/dev/shm python3 verification/link_observed.py --linker target/debug/bald-elf --baseline "$work/links"
```

These observations concern this test build. The inserted I/O, extra
allocations, build flags and code layout can affect timing or scheduling.
The correspondence of the observation sites to production calls, the
compiler, Cargo artifact selection, stable file contents during capture
and faithful transport of records remain assumptions. A passing replay
does not establish that an uninstrumented executable takes the same
route on every machine.
