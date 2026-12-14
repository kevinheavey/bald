# Checking a sequence of ELF publications from bytes

Can an incremental output be loaded in place of a fresh link? For
the [supported x86 object format](relr-corpus.md#scope), a check of the
linked file and its original objects answers that question for the named
data slots. The checker works for i386 and x86-64. Each image can have
its own layout, packing policy, load bias and relocation order.

## Recovering the witness

[Raw.inspect](../verification/RelrRaw.lean) takes the linked bytes, the
five input byte arrays in source order and a strictness flag. It reads
the program headers and dynamic tags to determine width and packing.
The static object reader resolves the source slots against the output
symbol table. The checker then validates the physical bytes, dynamic
actions and addends at those sites. Strict mode also checks canonical
packing and, on x86-64, acceptance by the incremental reader.

* `audited` and `complete` prove both directions of the connection
  with [the previous object audit](../verification/RelrObjects.lean).
  Every accepted field list, origin and packing flag is recovered
  exactly, so no field manifest or expected output is needed.
* `valid` gives the value and number of visits for every source slot.
  The entire mapped image for a given file is independent of the
  loader's operation order.
* `compare` applies even when the input objects differ. The observations
  from any two accepted files are equal exactly when the predictions
  from their respective input objects are equal. The observation is the
  visit count paired with the original word for a constant or the
  displacement from the runtime anchor for a pointer. The arithmetic
  wraps at the width of the file.

## Detecting a stale publication

[Raw.reusable](../verification/RelrRawReuse.lean) decides whether an
already audited file passes the same check for **new** input bytes. It
reuses the old view and reads the new object recipes and symbol placement,
without rescanning the old dynamic relocations. The `reuse_domain`
theorem characterizes when this shortcut is possible. Static resolution
must succeed with the same origin and the same ordered list of site
addresses. A placement change requires another full check.

Within that domain, `reusable_exact` proves the following.

* A positive decision means a complete check returns the identical view.
  For example, a reference can change to a different symbol whose
  displacement is exactly compensated by the new static addend.
* A negative decision means the old file fails a complete check even
  if strict packing checks are disabled. Changing a single observed
  constant suffices.

The proof reconstructs the intended dynamic records from their sites
and observations. The count distinguishes a literal from a pointer even
when their numerical values coincide. The packing policy and parity
determine the encoding of each pointer. Subtracting the same anchor is
injective on word-sized addends, including at wraparound. This criterion
only concerns the audited data. It cannot rule out a required rebuild
for other reasons such as a change to instructions.

## Following the published file

[Each successful group](../verification/RelrRawHistory.lean) consists of
an output, a fresh reference and optionally more references against the
same input object bytes. Each file is checked separately. No comparison
to a trusted linker is required. [The history proof](../verification/RelrRawTrace.lean)
shows that every reference agrees with the published file at every
source slot, even if their dynamic tables have different lengths.

There are two failure outcomes in [the executable model](../verification/RelrRawEpoch.lean).

* Retention requires identical length and every byte of the previous
  checkpoint, including padding and unrelated metadata. The previous
  observations still apply. The same image can now be loaded at a new
  bias in a different operation order.
* Withdrawal requires that an earlier checkpoint existed and the path
  is now absent. No output can be observed until a new publication.
  A subsequent retention claim fails without a new checkpoint.

`epochs` predicts the complete ordered sequence of observations and
absences from the new object revisions and the publication decisions
alone. `same_decisions` relates any two accepted sequences with those
same inputs and decisions. There is no bound on the number of changes,
failed attempts or restarts.

## What is checked outside the model

[The file adapter](../verification/RelrRawCheck.lean) reads the named
files and applies the transition checker to one group at a time. It
reports a withdrawal only on a missing path and propagates other I/O
errors. The generator checks the actual command, its exit status and
whether a replacement or fallback ran. The proof takes the supplied
snapshots, path observations and publication decisions as inputs. It
does not establish a filesystem protocol, compiler correctness, symbol
resolution beyond the supported object subset, or that a given link
command will produce an accepted image.

See [the raw corpus and reproduction instructions](relr-raw-corpus.md)
for real links and controls. For a single recorded batch with the Lean
modules compiled on `LEAN_PATH`, run

```sh
lean -DwarningAsError=true --run verification/RelrRawCheck.lean PATH_TO_EVENTS
```
