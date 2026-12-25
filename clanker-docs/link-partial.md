# Short cache writes and the next link

**A failed cache withdrawal can leave only a rename key.** On Linux a
file size limit of 112 permits the entire eight-byte strict key write
at offset 32 and prevents even the first byte of the rename key write at
offset 112. [disown_output](../crates/bald-input-cache-store/src/lib.rs)
tries the rename key first and still performs the strict write. In the
native trial the function reported failure, the strict key became zero,
and the reader returned the original rename key alone. This qualifies
the comment about writers in [RecordedCommand](../crates/bald-input-cache-format/src/recorded.rs)
when a write is interrupted. A surviving key does not by itself establish
that the executable is reusable.

## What the proof covers

Three theorems are about the shipped [cache I/O](../crates/bald-input-cache-io/src/lib.rs),
translated by Aeneas. [write_exact](../verification/aeneas/WholeWrite.lean)
says that `write_all_at` asks each call for exactly the bytes that are left, at
the offset of the first of them, and reports success only if none are.
[loaded_exact](../verification/aeneas/RelinkRecord.lean) says when
`is_loaded_output` accepts a file without a spare file exception.
[CachePatches](../verification/aeneas/CachePatches.lean) says which field of the
header each patch changes, and that the others stay.

The [Lean proofs](../verification/LinkPartial.lean) establish the following
properties over arbitrary initial file bytes.

* `replay_sound` turns a finite accepted sequence of projected iterations
  and syscall byte counts into a write history. `exact_prefix` states
  that every such history changes exactly a prefix of the requested
  range, copying the requested bytes and leaving every other byte alone.
  Success requires the entire request. An interruption retries the same
  slice. A zero return or terminal error ends the operation. `single`
  covers a one-shot write that stops on a short result, and `retry`
  shows that starting the same request over and completing it subsumes
  all earlier prefix effects.
* `withdrawal_exact` and `keys_and_identity` use the
  [transaction offsets](link-transaction.md). Each key is zero exactly
  when its unwritten suffix was already zero. The two lengths can vary
  independently. Neither write can affect the output identity.
  `rename_only` gives the boundary case above.
* `ordinary_iff` equates the ordinary stat test to agreement on all 40
  bytes of size, modification and change times, inode and device.
  `marker` characterizes the remaining equality requirement after any
  prefix of a stamp or identity write. A short write can match if the
  other bytes were already correct. `size_miss` proves that once all
  eight bytes of the withdrawn size have landed, no signed Linux file
  length matches, even if the call failed later.

## Native checks

Run `scripts/check-relr-proof.sh --images` on Linux x86-64, or after
building the modules and linker as in the [report](link-certificate.md)
run the following on an executable filesystem supporting write leases.

```sh
TMPDIR=/dev/shm python3 verification/link_partial.py --linker target/debug/bald-elf
```

The [probe](../verification/link_partial_probe.rs) uses the production
ELF entry point and cache APIs from the same Cargo build. The cache
format checks the running binary's build ID, so every trial seeds, updates
and reopens its own cache with one executable. The independent standalone
linker supplies the byte-for-byte reference. The [harness](../verification/link_partial.py)
sets `RLIMIT_FSIZE` only in the update process and ignores `SIGXFSZ`
there to observe errors. It exercises every byte boundary of each write.

| Production operation | Boundaries |
| --- | ---: |
| Both command keys | 18 |
| Transaction disown, 80-byte identity | 81 |
| Existing null output, 16-byte timestamp patch | 17 |
| Restored null output, 80-byte identity | 81 |

For the restoration case the harness installs the previously verified
bytes on a different inode and supplies the restored flag to
`commit_null`. A successful touch can return success even if the stamp
write was short. The probe drops the session, calls `sync_all` and opens
a fresh production reader. [Lean replay](../verification/LinkPartialReplay.lean)
checks the update status, all cache bytes and the stat comparison in 197
trials, rejecting 1,379 corruptions. Each trial runs a new incremental link,
checks its bytes and execution, and requires a further unchanged null hit.

The proofs assume normal Rust execution, reviewed event and operand
interpretations, nonoverflowing offsets, stable open-file identity, no
concurrent writers and syscall prefix semantics. The extra sync belongs
to the experiment. Power loss, dirty-page writeback order, mapped stores,
spare-file exceptions and digest admission are outside this result.
