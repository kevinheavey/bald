# What remains visible after an ELF output failure

An unsuccessful link can leave a previous executable, no executable,
or a new file. Even an error during restoration can leave the previous
file back in place. To determine which happened, separate the installation
of an output from the later decision to commit the whole transaction.

## Installation and restoration

[The MIR extractor](../verification/link_rollback_mir.py) projects the
Linux paths of [publish and restore_absent](../crates/bald-output-stage/src/lib.rs).
It checks three reviewed bodies, including the closure that detects a
vanished entry. It regenerates [13 installation traces and two restoration
traces](../verification/LinkRollbackMir.lean) and rejects four changed
branches and two changed operands. Each successful operation acts on two
roles, the final name and a saved predecessor. With an atomic exchange
the working name takes on the latter role.

[LinkRollback](../verification/LinkRollback.lean) gives these results
for ordinary outputs.

* `swap_exact` covers every projected installation path satisfying
  `Stable`, plus the case where publication stops before reaching the
  item. Successful installation exposes the new file and saves whatever
  was present just before installation. Failure leaves both roles as
  they were, provided any required compensating rename succeeds.
* `stranded` isolates the exception in the two-rename fallback. Moving
  the predecessor aside can succeed while both the installation and
  the attempt to put the old file back fail. The caller receives an
  error without the location of a saved predecessor. The old inode is
  still aside and the public name is empty. This is a conditional MIR
  result. The native tests force an installation failure with successful
  compensation.
* `restore_exact` models the two parts of Unix restoration. A hard
  link creates the original name without overwriting another entry.
  Only after this succeeds does the code remove the saved name.
  `refines` relates the successful branch to the [transaction model](link-transaction.md).
* `failed_batch` allows a failure partway through a group of distinct
  output names. After successful rollback each fresh-inode output has
  its predecessor, even if the loop never reached that item. Each output
  whose original inode was consumed for writing is absent.
* `history` identifies the visible file after arbitrarily many quiet,
  stable transactions. The last commit or failed reuse determines it.
  If neither occurs, the initial file remains.

For an installed candidate with a saved predecessor, `errors` shows
three distinct rollback errors under the stated syscall outcomes.

| Failed operation | Visible file | Saved entry |
| --- | --- | --- |
| Remove the candidate | New | Old |
| Create the hard link | Missing | Old |
| Remove the saved name | Old | Old, same inode |

A replaced public entry stays in place and blocks restoration. A changed
backup cannot be taken as the predecessor. The model allows one such
interference or error per installed item during rollback.

## Native comparison

[The Rust probe](../verification/link_rollback_probe.rs) links the same
Cargo artifacts as the ELF fixture. It uses `write_file`,
`write_fresh_file` and [OutputTransaction](../crates/bald-output-io/src/lib.rs)
on executable-mode files with distinct eight-byte payloads. It checks
inode identity, contents, outstanding names and deferred callback order.
[Lean replay](../verification/LinkRollbackReplay.lean) enumerates the
requests independently and compares each row's pre-installation,
post-installation, terminal and saved payloads, rollback status and
callback outcome. These observations check final effects. They do not
distinguish all internal paths with the same effects.

The main sweep covers all 1,000 ordered triples over two writers and
five outcomes. The outcomes are commit, rollback before publication,
rollback after publication, and an earlier or later sibling blocked by
a directory. Additional tests remove the working file, remove or replace
the published file, substitute a dangling symlink, replace the saved
inode or deny removal. An independent test exercises `restore_absent`
against an occupied destination and, with separate parent directories,
permits the hard link but denies cleanup of the saved name.

On Linux tmpfs with directory permissions enforced, 3,032 revisions in
1,021 histories matched, including 13 rollback errors and 617 pairs
of reverse-order retractions. Privileged users who can write through
read-only directories skip the permission-denial cases.

Run `scripts/check-relr-proof.sh --images` on a filesystem supporting
executable files, Linux exchange and inode reuse. To repeat these checks
with the modules built on `LEAN_PATH`, run

```sh
python3 verification/link_rollback_mir.py
TMPDIR=/dev/shm python3 verification/link_rollback.py
```

## Visibility across failed rollbacks

[Recovery.history](../verification/LinkRollbackReplay.lean) covers
arbitrary sequences of the 13 installation traces and an empty trace for
a skipped item. It permits a vanished destination, failed compensation,
lost backups, removal errors and failed restoration. The most recent
operation that changed visibility determines the final public file.
A failed cleanup can leave the old generation in place, a failed removal
can expose the unsuccessful candidate, and a changed identity can leave
a foreign file visible. The model distinguishes these causes even when
the bytes happen to agree.

`Native.actual` applies that classification to the pipeline's attempts.
`Native.committed` recovers the originating successful attempt and its
approval when the decisive action was a commit and all successes were
checked. A null hit without installation preserves the preceding origin.
The replay checks the classification after each native step and exercises
1,792 combinations of prior file, trace, reuse, compensation, commit and
rollback outcome. The latter are model checks, including combinations
that need not be reachable in the real driver.

## Mapped writes and provisional images

[The mapped writer replay](../verification/LinkMappedReplay.lean)
combines the isolated-piece scheduler with the output guard.
[The translation](../verification/link_mapped_mir.py) checks six reviewed
MIR bodies, including the scoped worker, revision filter and destructor.
It reconstructs normal branches for both serial and parallel state staging.
Lean checks the event sequence for every combination of the write result,
required ledger, staging, publication and state save. Six mutation controls
change branches or operands. This relies on the interpretations of calls
and on the projection of a successfully staged output.

* With a private working name and successful cleanup, a failed store can
  leave completed writes only in the working inode. A late failure to
  publish a required archive ledger causes the guard to discard the
  candidate, even when the image has been installed. Failure to save
  optional state allows success with the unpublished revision marker.
* When an existing executable is writable but its parent directory denies
  both rename and unlink, Bald can write directly through the public name.
  A failed removal leaves that inode visible. `failed_direct` and
  `partial_example` show why this can expose changed bytes even though
  the operation failed. This fallback is separate from staging under
  a working name.

[The probe](../verification/link_mapped_probe.rs) uses the actual
`ProvisionalImage`, `Writes::store_in`, state writer and transaction on
a shared file mapping. On a Linux filesystem enforcing directory modes,
288 transactions covered both name policies and both state staging
modes, with no injected service failure, a blocked staging path, a blocked
ledger install or a blocked sibling output. The last request varied
from zero to eight bytes with four bytes of room. Of 128 partial writes
induced by out-of-range requests, 64 remained visible, all in the
denied-directory case. Twenty successful image installations were followed
by required ledger failures. The invalid queues are API tests. They do
not demonstrate that an ordinary ELF invocation can generate one.

[Normal ELF commands](../verification/link_transaction.py) separately
exercise seven late dependency errors in a restricted directory. The
unchanged hit kept the previous output. Six changed commands reported a
cleanup failure and left a complete, changed executable. Every retry
matched a cold build, including three reversions to the original inputs,
and the next invocation hit the cache. Privileged users who bypass
directory permissions skip these cases.

## Real replacement queues

[The observer](../verification/link_stores.py) captures requests and
the pre-store mapping from the replacement and repeated replacement
writers. Python checks that the mapping equals the preceding public file
resized to the new length, including zero extension. This condition
restricts these histories to cases where preliminary image copies do not
change the starting bytes. A separate serial reconstruction must agree
with the entire output.

[LinkStores.complete](../verification/LinkStoresReplay.lean) starts from
the preceding public file. Lean checks all write bounds and readback
ranges and scans every other byte for changes. The observer builds the
[scan](../verification/LinkByteScan.lean) once with Lean and `leanc` for
the folding and movement histories. `scanBytes_eq` proves by definitional
equality that the byte-array scan uses the proof's zero-extending reader
and interval test. Under the scheduler's
ordering and isolation premises, both the serial and split stores
succeed and reproduce every output byte. The default observer walk
including the table supplied 25 queues and 439 writes. The two folding
histories supplied six more queues and 84 writes. The 558-command
triples walk alone supplied 134 queues and 2,684 writes. No out-of-range
request was observed in those links.

The results assume normal returns, exclusive access to the mapped inode,
stable directory permissions in the direct-write case and the stated
cleanup outcomes. Faults during a memory copy, other writers, process
death, persistence and general scheduling outside the model remain
outside these claims. The controls and observers run only in verification.

## Assumptions

The projection trusts rustc, the extractor and its reviewed labels.
The effects assume ordinary POSIX rename, exchange, hard link and unlink
semantics. In particular a failed operation leaves the names unchanged.
The model takes the staging choice and identity observations as inputs.
It assumes private working and saved names, distinct paths, accurate
metadata, no races during the calls and successful cleanup of unpublished
working files. The simpler success theorem uses `Stable`, which excludes
a concurrently vanished destination
and assumes that a missing name on the simple rename path was actually
absent. The proofs do not cover kept diagnostic reports, aliases between
outputs, arbitrary combinations of simultaneous failures, process death
or storage durability. A successful rollback cannot reconstruct bytes
already overwritten through a reused inode.
