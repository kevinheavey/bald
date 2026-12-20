# From an ELF invocation to publication

A successful exit and a correct file answer different questions. The
normal Rust paths tell us which producer returned and whether the
transaction committed. The file checker establishes which inputs the
executable implements. The combined theorem requires both pieces of
evidence for the invocation under review.

## Checking one candidate

[Production.check](../verification/LinkProduction.lean) takes an
[approval](link-driver.md) for a file, the [Rust expansion report](link-inputs.md),
the cache's dependency paths and the bytes of the cache and replacement
state. It returns a value indexed by that approval and evidence. Its
construction checks all of the following.

* The command and captured files give exactly the reported source,
  including the bytes of unselected archive members. Every regular
  object and the archive occur in the dependency notes. The script
  enters through the command check.
* Decoding that source gives the job used to recover the placement
  from the approved file. The [cache records](link-placement.md) give
  the same placement. The placement includes the current body even
  when an old entry forwards to it.
* The direct or forwarded certificate and unwind evidence apply to
  that source and file. If an [archive report](link-discovery.md)
  passes for the same invocation, `Checked.discovery` proves that
  its job is exactly this one.

`Checked.revision` then runs the [COMDAT, binding and repair model](link-comdat.md)
with the cache placement. Reuse succeeds for arbitrary previous bytes
and binding cache rows. Disabling reuse forces a full build. Every
refreshed binding row is usable and the resulting observations agree
with every successful fresh construction. These are model rows, distinct
from the on-disk dependency and placement records.

For two checked files, `Checked.physical` supplies the actual field
lists and bytes, including any forwarding jump. `transition` takes a
checked [reverse index answer](link-closure-mir.md) for this pair.
Starting with the previous file, writing the adopted fields gives the
current file's bytes at every live field. Either endpoint can be
forwarded. The claim leaves padding and abandoned bytes unspecified.

## Which producer and which commit

[Pipeline.Calls](../verification/LinkPipeline.lean) requires paths in the
[dispatch](link-dispatch.md) and [transaction](link-transaction.md) MIR
tables. Its interface relates the option from the fast check to the
caller branch, the backend result to the runtime, and the completion
and commit results to their callers. The result of full expansion is
an external input.

For any such normal execution ending in success, `Pipeline.certified`
combines the path with a checked snapshot. The fast result agrees with
the service policy. A fast success propagates directly and selects
reuse for reconstruction. A decline reaches full expansion and selects
the full reconstruction. In either case completion passed publication,
commit cleared the transaction and the runtime requested no rollback.

[Selective repair](link-demand.md#what-carries-over-to-the-next-edit)
also uses `Pipeline.Calls` for direct static inputs with SIZE uses.
It combines the selected producer with the rollback model. Every visible
generation after the resulting sequence has a fresh counterpart that
agrees on its live fields.
The theorem also supplies the physical certificate, placement evidence,
binding row validity and fresh agreement. `possible` witnesses both
branches with paths in the tables.

`Calls.failure` handles normal errors after entry into the backend case
split. They request rollback and abandonment. After a backend success,
either completion failed or commit failed while retaining rollback
state. The [late failure trials](link-transaction.md) show why this
cannot imply unconditional preservation of a previous native executable.

For the opt-in driver, `Production.publication` instead uses the
successful atomic publication result for either producer. The bytes
that become public are exactly those of its approval. That driver only
requires the original image and unwind checks to publish. Checking the
additional production evidence is an offline operation.

## What remains visible after a sequence of attempts

[Pipeline.Native.history](../verification/LinkPipeline.lean) follows a
single ordinary output name. For any finite list of backend attempts,
look backwards for the first success or failure that consumed the old
inode. A success leaves its candidate visible. A consuming failure
leaves the name absent. If neither occurred, the starting file or its
absence persists. This distinguishes a fast cache hit from inode reuse.
For example, an unchanged hit can commit without installing a file.

The proof takes the result from the runtime trace and the storage
effects from [rollback](link-rollback.md). It needs faithful observations
of consumption and swap operations, stable identities, successful
compensation and error-free rollback. An unchanged hit without a swap
must match the prior bytes. Early invocation errors before backend
dispatch are outside the history. Every success requires an approval
and checked production evidence for the same command and bytes.
Failures impose no constraint on the candidate bytes.

`Native.published` uses the determining success to recover the physical
certificate for the visible executable. For every prior cache, the
corresponding reconstruction agrees with every successful fresh build.
The theorem does not infer approval from an exit code.

## Evidence and assumptions

Run `scripts/check-relr-proof.sh --images` as described in the
[certificate report](link-certificate.md#limits-and-reproduction).
The [input replay](../verification/LinkInputsReplay.lean) checks the
combined evidence for each successful image. Three negative controls
remove the notes, cache bytes or reported regular paths from an
otherwise acceptable case.

The [observed build](link-observer-build.md) records the full and fast
return paths and transaction outcomes during the warm invocation.
[The recognizer](../verification/LinkObserved.lean) constructs the call
witness from this stream and checks the full path's input bytes and file
selection. The ordinary build supplies the comparison history.

The path theorem requires faithful reports and call handoffs, stable
inputs and the filesystem effects of successful calls. The
[rollback](link-rollback.md) and [short write](link-partial.md) checks
model specific effects under explicit OS contracts. The Rust service
implementations, optimizer and OS remain outside the composition.
No theorem infers a correct executable from a successful exit alone.
