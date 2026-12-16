# ELF publication and recovery

**An unsuccessful native link can remove a previously valid executable.**
The native transaction can reuse an output inode. Removing a failed generation
then leaves no saved file to restore. This matters when applying the atomic
publication assumption in [the certificate report](link-certificate.md).
The production linker already tests withdrawal after a failed patch in
[fast_relink_safety.rs](../crates/bald/tests/elf/fast_relink_safety.rs).

## Reproducing a late failure

[The regression test](../verification/link_transaction.py) runs the Linux
x86-64 ELF linker through its `ld.lld` frontend with a static executable,
two callers and one provider. It first establishes a working executable and
two nonzero cache command keys. Replacing the dependency file with a directory
makes `--dependency-file=dep.d` fail after the backend returns. This flag
extends beyond the exact argument grammar of the image certificate. The
test checks the failure diagnostic, the route in the linker's statistics,
the previous executable and the two little-endian keys on disk.

| Failing route on executable tmpfs | Output after failure | Command keys |
| --- | --- | --- |
| Null, same inputs | Previous bytes | Both zero |
| Patch, changed return value | Missing | Both zero |
| Replacement, larger function | Missing | Both zero |
| Full, added `--gc-sections` | Missing | Both unchanged |
| Same full link with a reader holding the old file open | Previous bytes | Both unchanged |

An open reader prevents acquiring a write lease. Byte preservation here makes
no claim about timestamps. Every trial removes the directory and requires a
successful full link followed by a null link with identical bytes. The
repaired image must match a cold incremental image byte for byte in a new
directory. The [history oracle](../verification/link_history.py) also checks
the repaired and nonincremental images' relocations and runs both executables.

## What Lean checks

[LinkTransaction](../verification/LinkTransaction.lean) checks normal return
traces in [the generated tables](../verification/LinkTransactionMir.lean).

* `runtime_exact`, `complete_before_commit` and `dependency_failure` cover
  [the runtime](../crates/bald-native-runtime/src/lib.rs) and
  [link completion](../crates/bald-link-outcome/src/lib.rs). After backend
  success, completion must succeed before output commit. A completion or
  commit error runs rollback and the cache abandonment check. Only accepted
  commits reach the strategy's finish call. The main transaction is tracked
  separately from failure reports. The parent can already be notified
  during completion, before the final commit.
* `publication`, `rollback_order` and `rollback_guards` cover
  [OutputTransaction](../crates/bald-output-io/src/lib.rs). A failed swap
  restores staging metadata. A successful displacement saves the old entry.
  Rollback visits retractions, touched outputs and saved entries in that
  order, reversing each traversal. Removing a visible ordinary output checks
  identity and regular file type. A restore call requires a known matching
  saved identity and a failed metadata lookup on the original path.
  `rollback_effect` models one ordinary path with successful operations
  and no races. It distinguishes removal without a saved predecessor,
  restoration and deletion of a separate working name.
* `null_protocol` and `marker_protocol` cover
  [cache updates](../crates/bald-fast-relink-commit/src/lib.rs). Restored
  null outputs use a full identity patch. Existing ones use timestamps.
  The patch marker write requires prepared fields, a checksum, the code
  root step, a settlement attempt and an available identity. A plan carrying
  a code root must successfully withdraw its old identity first.
* `late_fast_recovery` composes a dependency failure with fast completion
  and a successfully opened loaded cache. Even a reported rollback error
  reaches [both withdrawal attempts](../crates/bald-input-cache-store/src/lib.rs).
  `distinct_writes` and `withdrawal` check the extracted offsets and values.
  The rename word at 112 and strict word at 32 are outside the output identity.
  Each successful write zeros its own word independently of the other result.
  Opening the cache and completing these writes are best effort.

## Rechecking and limits

Run `scripts/check-relr-proof.sh` for the Lean and MIR checks. For the five
failure histories, include `--images` on a host with an executable filesystem
that supports write leases. To run only those histories, use

```sh
cargo build --locked -p bald-elf --no-default-features
TMPDIR=/dev/shm python3 verification/link_transaction.py --linker target/debug/bald-elf
```

[The extractor](../verification/link_transaction_mir.py) checks normalized
instruction fingerprints for 30 Rust dev MIR bodies and compares fresh
tables with those compiled by Lean. Fourteen mutations must both change
the projection and fail review. The extractor walks normal successors,
merges equal projected histories at the same block, and uses separate
one-iteration projections for the output loops. It correlates the completion
error with a refused commit and the failed field checks with a false status.

This relies on rustc, the extractor, event labels, correlated branches and
the contracts of calls such as eager array mapping. The Lean [graph reader](../verification/LinkDispatchGraphReplay.lean)
parses the normal successors in rustc output independently. It checks
all 21 transaction tables and all 12 [driver tables](link-dispatch.md)
for missing and extra traces. The [sites](../verification/LinkTransactionSites.lean)
supply labels and correlated branch choices. For a loop iteration, a
second visit to the header marks the end of the item. The transaction
results establish call order under these assumptions. They leave callee
internals, races between checks and system calls, durable persistence,
unwinding and crash recovery open. The five histories provide concrete
filesystem outcomes for the tested environment.
