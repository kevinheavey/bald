# Incremental links after RV64 relaxation

An eight-byte call can become a four-byte JAL. A following alignment
directive can then drop a different amount of padding. In this case a
body patch must compare and copy bytes using two offsets. The source
offset still refers to the object. The destination offset has already
lost all earlier deletions.

## Checking the edit

[The observer](../verification/link_relax_capture.py) records the input
and prior output slices, relocation windows, deletion pairs and the
comparison verdict in `bald-input-cache-patch`. It runs before the
unchanged test can omit a contribution. A second
[observation](../verification/link_patch_capture.py) in `bald-output-patch`
captures the complete validated writer plan and preceding file before
the first store.

[The decoder](../verification/LinkHistoryArchRecord.lean) checks the
input section header and contents against the object, and the old
output slice against the previous publication. It rebuilds the window
list from the reference relocation rows. It runs the RV64 optimizer
from the original input plan, sorts the nonempty deletions by input
position and checks the observed choices. This profile uses direct
links with the edited contribution in the first object, separate
relocation windows, no GOT rewrites and a single compared contribution
responsible for the entire patch plan.

[The byte model](../verification/LinkPatchRelax.lean) filters the input
and shifts each protected range by counting surviving bytes before
its endpoints. [The offset proof](../verification/LinkPatchShift.lean)
shows that at every surviving position this is equivalent to subtracting
the sizes of completed deletions. It handles adjacent deletions, empty
windows and the complete removal of a protected range.

[The inner loop](../verification/LinkPatchCutLoop.lean) consumes only
deletions belonging to the current window. [The slice proof](../verification/LinkPatchCutRange.lean)
identifies each ordinary gap at its new offset. [The outer loop](../verification/LinkPatchCutPlan.lean)
includes the terminal gap and gives the exact ordered writes. The
comparison skips the section precisely when all those ranges already
match. A skipped edit can still go through the patch writer with zero
operations. [The replay](../verification/LinkPatchRelaxed.lean) decodes
the header and checks that empty plan too.

## From the preceding file to both loaders

[Each patch](../verification/LinkHistoryArchEdits.lean) starts with the
last published file. A null hit keeps that file. A full link can change
the instruction widths or replace a call target. Every candidate must
pass an independent placement and relaxation audit, and the fresh
plan must also be valid at that placement. Only then does replay
compare the candidate with the published file and the fresh link with
the output of the Lean command.

[Agreement](../verification/LinkHistoryArch.lean) requires the same
live field values and entry-relative addresses. The two executables
can have different file offsets and load addresses. This excludes
layouts requiring a different relaxation or an absolute field with
a different value. The check also requires coverage of the entire
relaxed extent by fresh instruction and literal fields.

[The publication theorem](../verification/LinkHistoryArchProofs.lean)
applies at every patch in any accepted history. At each surviving
input position, [both loaders](../verification/LinkHistoryArchBytes.lean)
read the same byte. A protected position retains the byte in the
previous output at the shifted offset. Every other position has the
current input byte. As with the [static observer](link-observer-build.md),
the capture sites, transport and classification of the actual native
commands remain trusted.

## Extracted copy coordinates

The pinned Aeneas fork rejects the direct functional translation of
[the gap planner](../crates/bald-input-patch-spans/src/lib.rs) because
of the nested loop's outer continuation. The fork's `lean-fixes` branch
translates it since `7a8ce2ca`. The reference check uses
the fork's normal control and typed data projections of that same
function. [Symbolic execution](../verification/aeneas/LinkCutOperands.lean)
recovers the three fields actually passed to the vector push.
[The control check](../verification/aeneas/LinkCutControl.lean) follows
both back edges, the sentinel, the checked subtraction and addition,
and the normal rejection and return paths. It checks the two running
counters and the previous deletion end separately.

[The theorem](../verification/aeneas/LinkCutHistory.lean) uses these
coordinates for the gap spans at each accepted patch. It connects the
zero-store comparison and the validated queue to both loaded files.
[Controls](../verification/aeneas/LinkCutChecks.lean) substitute the
original input offset for the destination, lose a deletion count and
reverse the branch at a window boundary. The first change produces a
different decoded destination. The others fail the control check.

The projection assumes normal iterator order, slice lookup, successful
allocation, space for the window count plus sentinel and a 64-bit host.
It uses the meaning of the recognized Rust operations in the cursor
model. The RV64 comparison verdict and the producer's recorded plan
are checked independently. The proof does not establish a functional
translation of the whole Rust cache or relaxation pass.

## Regression tests

[The test](../verification/link_relax_history.py) runs as part of
`scripts/check-relr-proof.sh --images`. For both RV64I and RV64IMAC,
the caller stays unchanged across literal edits, an excluded-section
edit, a cache hit, a change of call target and a return to the original
object. Cold, ordinary cached and instrumented Bald agree on every
file byte. A fresh Lean link supplies the fourth executable. The test
runs all four with `qemu-riscv64` when it is installed.

Sixteen revisions exercise eight patches, including two empty plans,
two null hits and six full links. The 26 controls include a stale
protected call. For that edit the previous file, copy plan, ordinary
input bytes and publication all agree. Only the new target in the
relocation table and the corresponding fresh link expose the stale
call.
