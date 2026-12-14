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

## Assumptions

The projection trusts rustc, the extractor and its reviewed labels.
The effects assume ordinary POSIX rename, exchange, hard link and unlink
semantics. In particular a failed operation leaves the names unchanged.
The model takes the staging choice and identity observations as inputs.
It assumes private working and saved names, distinct paths, accurate
metadata, no races during the calls and successful cleanup of unpublished
working files. `Stable` excludes a concurrently vanished destination
and assumes that a missing name on the simple rename path was actually
absent. The proofs do not cover kept diagnostic reports, aliases between
outputs, arbitrary combinations of simultaneous failures, process death
or storage durability. A successful rollback cannot reconstruct bytes
already overwritten through a reused inode.
