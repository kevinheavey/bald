# Publishing a checked static link

[LinkRun](../verification/LinkRun.lean) is an opt-in driver for the
[static command subset](link-certificate.md#limits-and-reproduction).
It runs the production linker in a private directory. Its public output
is a different file. A corrupt cache, a failed attempt and even a
successful link with stale bytes are all possible producer outcomes.

## One revision

1. Parse the command, snapshot the named inputs and check the supported
   archive and script syntax. Both attempts use the same captured bytes.
2. Run the incremental command in `warm/`. This directory retains its own
   output and cache across calls. The Rust linker can choose any of its
   normal routes, including a full link.
3. On a successful exit, read the candidate into memory. Reconstruct the
   live fields from the current objects. Require a direct or forwarding
   certificate and the [unwind certificate](link-unwind.md) at the same
   placement.
4. On producer failure or failed certification, retry once in `fresh/`
   with the old candidate removed, `BALD_CACHE=0` and `--no-incremental`.
   Apply the same checks.
5. Write the approved bytes to `next`, make the file executable by its
   owner and read it back. Only after an exact comparison does one rename
   replace `out`. The private cache can survive a failed attempt. Each
   later candidate needs a new certificate.

Isolation matters even for a refusal. In one [native test](cache-wire.md)
the production restoration path moves a retained copy into place before
its content check fails. Here that change affects only the private file.

## Guarantee

[LinkDriver](../verification/LinkDriver.lean) represents either producer
result as arbitrary bytes or an error. `check` constructs an `Approval`
indexed by the invocation. The approval contains the checked file and
a proof of `Allowed`. The only function that renames a file in the
runner takes an approval. The following results hold in Lean.

* `fallback` classifies both attempts. A fresh result requires failure
  of the warm attempt. Failure to obtain an approval requires both
  attempts to have failed. The executable instantiates the same
  `choose` function with IO to make the second invocation conditional.
* `publication_exact` also requires successful staging and rename.
  `publish_or_preserve` proves that each success publishes certified
  bytes and each failure leaves the previous public file unchanged.
  For any finite sequence, `history` identifies the last successful
  publication and every subsequent refusal, or proves that the initial
  file (possibly absent) remains after a sequence of failures.
* `Approval.revision` uses the same inputs and placement for the unwind
  lookup theorem and [MIR revision policy](link-comdat.md).
  The recovered layout gives a feasible fallback for any previous image,
  cache, reuse decision and proposed placement. The resulting normalized
  observations equal those of the source.

The proof assumes a private session directory, a producer that writes
only its requested artifacts, stable input reads and the OS contract of
a single atomic rename on one filesystem. It models the staging and
rename result as a Boolean. The subprocess, filesystem operations,
compiler, concurrency and crash durability have no mechanized proof.
There is no guarantee the producer will return an acceptable candidate.
The default Rust command does not use this driver. Its
[dispatch proof](link-dispatch.md) covers normal control flow and
the [transaction proof](link-transaction.md) follows publication and
rollback calls. Neither ensures that failed native links preserve the
previous executable.

## Exercise

Run `scripts/check-relr-proof.sh --images` on Linux x86-64 with an
executable temporary filesystem supporting write leases. The
[test](../verification/link_driver.py) submits the default history's input
snapshots as a new series of links. It compares the published programs'
output with the fixture's independent word vectors. It checks preservation
across both invalid revisions. The test does not repeat external edits
to the private cache from the original history.

A second producer injects stale successes, malformed files and exit
failures. The test checks the invocation sequence and publication bytes,
including a successful fresh retry, no unnecessary retry after success,
an initially absent public file, and an obstructed staging write.
Unknown flags and an unsupported script must fail before any producer
call. Injected candidates are never executed.

The Python test uses Lean's bundled `leanc` to compile
[byte comparisons](../verification/LinkByteScan.lean) in the session
directory. Both producer input checks and staged output checks use the
same array equality as the interpreted runner.

With the compiled modules on `LEAN_PATH`, the runner can also read the
snapshot directory and arguments from each line of an existing
[history manifest](link-history.md#reproduction). This example uses a
new directory for one session.

```sh
session=$(mktemp -d)
(cd verification && lean -DwarningAsError=true -o "$session/LinkByteScan.olean" LinkByteScan.lean)
ln -s "$PWD/target/debug/bald-elf" "$session/ld.lld"
cut -d ' ' -f 4- "$work/links" |
    LEAN_PATH="$session:$LEAN_PATH" lean -DwarningAsError=true --run verification/LinkRun.lean \
        "$session/ld.lld" "$session/session"
```

Each input line produces `warm`, `fresh` or `preserved` on stdout.
Diagnostics go to stderr. Read the per-line result to detect refusals.
The last published executable, if any, is `$session/session/out`.
