# Fast relink cache admission

## When a patch may be tried

[RelinkAllowed](../verification/RelinkAllowed.lean) states what Bald knows whenever it tries to patch
the output of an earlier static x86-64 link:

- **`Allowed`**, the comparison of the cache with the present. The command has the recorded hash, or
  only names of inputs or rustc's codegen units differ. The output is the recorded file, or a copy that
  Bald put back. Each recorded input has its recorded size and times, or its recorded size and hash, or
  is one that the patch was given. The files that the link sought in vain are still missing. An input
  has moved only if its name cannot reach the output. No plugin ran if an input changed.
- **`Trust`**, what no program can check: that times and hashes tell files and commands apart.
- **`stays`**, a theorem: with both, the output has the bytes that the earlier link wrote, and each
  input that the patch was not given has the bytes that it read.

A cache that opens is assumed to say what the earlier link wrote (`Describes`). That is
[stream 92](lean-linker-roadmap.md#parts-of-an-incremental-link).
Before the comparison, `bald-dso-interface-relink` can write the size, times and hash of a changed shared library into
its note, if a link reads the same from it ([why](shared-library-interface.md)). For such an input `stays`
speaks of the new bytes, and `Describes` also assumes that a link with them writes the same output. This is tested and not proved.
The recorded hashes of the command and the identity and digest of the output have no checksum of their own.
Damage there is noticed only because the exact comparisons fail.

A cache can have a file beside it that says where earlier patches put objects. `Follows` is a separate
assumption about it: it names each object as the cache does, and no two alike. Then a lookup by name finds
the right object (`placed_found`), and an object that it does not find was never moved (`placed_missing`).
[Until 2026-12-24 a renamed input broke this](cache-wire.md#objects-that-a-link-names-anew). `Renames::follow`
keeps it now, which is tested and not proved.

**Proved about the shipped Rust** (catalog `relink`), with reads of the filesystem as arbitrary functions:

| Module | About | Says |
| --- | --- | --- |
| [RelinkRecord](../verification/aeneas/RelinkRecord.lean) | `CommandMatch::check`, `prove_output`, `file_verdict`, `contents` | When each accepts a command, an output or an input |
| [RelinkJoin](../verification/aeneas/RelinkJoin.lean) | The same | These are the fields `command`, `output` and `inputs` of `Allowed`, if the operating system tells the truth (`Disk`). If `prove_inputs` succeeds, `Allowed` holds: `relink_allowed` for an unchanged command, `renamed_allowed` where only names of inputs differ, `churn_allowed` where only codegen units do |
| [RelinkInspect](../verification/aeneas/RelinkInspect.lean) | `inspect` and its three routes | Every candidate of the sweep has the recorded size and hash, or a patch was made from its new bytes. None is left out, and nothing is patched if a plugin ran |
| [RelinkManifest](../verification/aeneas/RelinkManifest.lean) | `manifest::decode` for an unchanged command | There is one check for each note of the cache, under the same name |
| [RelinkRename](../verification/aeneas/RelinkRename.lean) | `decode_rename` | Each old input is checked under the name in its place in the new command. No name stands for two. The plan lists every input with a new name, which the checks of names read |
| [RelinkChurn](../verification/aeneas/RelinkChurn.lean) | `fates`, `churned` | Where codegen units came and went, the inputs are paired by their stable names. The ones without a pair are gone, and no other is dropped |
| [RelinkUnits](../verification/aeneas/RelinkUnits.lean) | `churned_paths` around these two | The command has the recorded hash without its units, no plugin saw the inputs, and no two share a stable name. The inputs that stay have their old order, or `reordered_rlibs` accepted the new one. Only codegen units came or went, the plan lists the new names, and the inputs given to the proof are those that `churned` leaves |
| [RelinkPrepare](../verification/aeneas/RelinkPrepare.lean) | `prepare` | An object is only laid out again if the options, the reason and the names allow it, whichever way the changes were found |
| [RelinkSweep](../verification/aeneas/RelinkSweep.lean) | `sweep` and `prove_inputs` | A relink goes ahead only if the output was checked, no missing file has appeared, and every input is unchanged or has a patch |
| [RelinkOptions](../verification/aeneas/RelinkOptions.lean) | `declined`, `refusal`, `for_miss`, and the checks of renamed inputs | Which options neither kind of patch takes, that every renamed input is an object or an ordinary archive, and that no object is laid out again if the output or an input could not be proved |
| [RelinkStamp](../verification/aeneas/RelinkStamp.lean) | `fold_stamp` | No file shows the stamp zero, which stands for times that have not settled (`Trust.settled`) |
| [RelinkSections](../verification/aeneas/RelinkSections.lean) | `patched` | Which types of unloaded sections a patch may leave to itself |

**Taken on trust:**

- *Times.* An input with its recorded size, modification time and stamp is not read. The stamp has 32
  bits and mixes the inode with the change time. If a file could still change within a clock tick when it
  was recorded, its stamp is recorded as zero and it is read again.
- *Output.* It is known by its inode, size and times. Its digest is only compared if the times are coarse,
  or if the cache describes nothing but the output.
- *Hashes.* Contents and commands are compared by 64-bit hashes. The command's covers the arguments, the
  linker's build ID or times, the directory and the mode of new files.
- *Names.* A file called `*.rcgu.o` is taken for an object when it moves and another input changed.

- *The loops that run in parallel* (`InOrder`): `every`, `repairs`, `read_rest`, `probe_renamed` and
  `patch_renamed` return one answer for each item, in order. They are a few lines each around Rayon's
  `map` and `collect`, with `map_par`, which has no model yet.
- *What was read* (`Present`): the size and hash of the bytes in memory are those of the file, also where
  `unchanged` compares it piece by piece, and `decode` hands on every missing file and the mark of a plugin.
  Every option that the command has is one that this kind of patch can follow (`options`), which
  RelinkOptions proves function by function.

**Not proved.**

- The calls between these: `cached_replace_relink`, `ReplaceRetry::inspect` and `inspected` hand on what
  `prove_inputs` returned.
- `reordered_rlibs`, that the new order of `.rlib`s does not matter.
- `bald_input_cache_manifest::read`, that a codegen unit that came is read whole.

The parts of `inspect` and `decode` that only refuse, or only choose how to read, are opaque: they cannot
make a changed input pass. Aeneas gets the MIR of another crate after the compiler has placed the drops, and
rejects a value that is moved out of in one branch only. So an input crosses these functions whole.

The functions were split for these proofs. The first splits cost 1% of the instructions of an unchanged relink and
2% with one renamed object: every input went through one more pass and one more lookup. Without those, a relink of
3,001 objects takes fewer instructions than before the proofs (callgrind, one thread):

| Relink | Before | Now |
| --- | ---: | ---: |
| Unchanged | 11.38 M | 11.26 M |
| One object renamed | 14.78 M | 14.46 M |
| All renamed | 35.25 M | 34.71 M |
| One codegen unit gone, only `churned_paths` | 17.95 M | 17.66 M |
| One codegen unit more, only `churned_paths` | 17.74 M | 17.29 M |

**Cases that were admitted by mistake**, found while stating this:

- An edit added, removed or changed a request for a library (`.deplibs`), and an object was laid out
  again. The library was then missing from the output, or stayed in it.
- A shared library without a soname moved in the same build as an edit that lays an object out again. The
  output still named its old path. An edit in place had always checked for this.
- The same library moved alone, after an object had been laid out again. If it was over the 64 MiB that the proof
  of an edit in place reads, that proof stopped before it compared names. The next one found nothing changed, and
  its answer was not checked. Tests that pass `--no-fork` cannot see this: such a link does not hash a large file.

## The deleted Kani checks

> **Deleted (2026-12-19):** the driver and its proof crates spliced extracted
> production items together with `include!` and were removed with the other
> include-based Kani proofs, along with the `cache-admission` CI job. This page
> records what they established; the files remain in the history before that date.

Run `python3 verification/link_cache.py` on Linux x86-64 with Rust 1.100
and standalone Kani 0.68.0. Use `--harness NAME` for a single Kani check.
The driver takes the Rust items from the
current checkout and compiles them in a temporary proof crate. There are
no added release instructions. The source list in `generate` identifies
the exact production bodies used.

The full run uses four Kani workers after the native graph check. On
four local CPUs the serial runs took 35.6 and 38.2 seconds. With four
workers they took 18.5 and 18.1 seconds. Both modes verified the same
six harnesses with matching property counts. The driver requires the
complete success summary even when Kani exits with status zero.

## What the decisions establish

* Admission calls
  `foreign_relink_within → prove → prove_inputs`. The oracle gives necessary
  and sufficient conditions for each of Full, Null and Changed. All four
  current and recorded command hashes are symbolic 64-bit values. The
  production argument selector applies the rename veto and the production
  `CommandMatch::check` chooses the manifest mode. A nonzero exact
  match takes priority. A nonzero rename match with a nonzero current
  strict hash still needs the positional proof. This includes the
  decoder's RenameOnly case even though normal writers never emit it.
* The same call crosses the production output stat and digest gates.
  Without a validated restoration, reuse needs a regular file with the
  recorded device, inode, size and mtime. The ctime must agree or be
  explained by the spare note. A coarse record needs a matching seal.
  A manifest-only seal must match even on a fine clock. These checks
  apply before the model supplies the input-sweep and inspection results.
  A content change under the null-only flag forces refusal.
* Input check runs the real serial
  sweep on one file or directory plus one negative dependency, then
  `inspect_candidate` on any candidate. It checks the exact classification
  as unchanged, timestamp repair, patch or refusal. Sizes and file
  timestamps range over their native widths. The model can supply bytes
  and a digest up front or read during inspection. Both paths use the
  same stable snapshot. The read length is separate
  from the stat length. A new file at the previously missing path refuses
  reuse. A directory needs a known matching listing hash. The production
  digest fold maps any 128-bit hash to a nonzero record.
* Retry consumes an actual
  `ReplaceRetry`. The admission harness checks issuance only for one
  observed candidate after the other gates pass and a patch proof fails,
  with an incremental cache, no positional rename and no null-only flag.
  A missing cache or a distinct loaded instance with identical generation
  bytes cannot consume it. A changed or unreadable file identity after
  reinspection forces a full verdict.
* Cache state checks
  `open_loaded_cache` against arbitrary device and inode changes between
  loading the cache and opening it for update. It also checks
  `valid_notes` with one file note and two independently valid, invalid,
  matching or unrelated paths. If the environment flag is set, at least
  one probe must be present and every probe must match.

The native positional check runs
`decode_rename` over ordered lists of zero to three direct inputs from
two four-name alphabets. There are 289,000 cases including duplicates,
size and hash aliases, unknown hashes, changes to the rustc session or
unit name, inconsistent counts and failed index repairs. The oracle
compares equality of every pair of positions in the old and new lists
and checks that moves among existing names preserve the recorded content
class. For the 1,016 accepted cases it checks the exact direct-list, note
and index writes, key-check destinations and both new command hashes.
This enumeration uses the standard library hash maps in place of FxHash.
The enumeration has no recorded warnings. Before `decode_rename` runs,
`manifest::decode` refuses a positional rename when the cache recorded a
warning other than a command-only one: a reused link replays warnings
verbatim, and they name inputs by their old paths.

## From persisted bytes

[Cache wire tests](cache-wire.md) exercise the production serializer,
mmap reader, retained-output restoration and fast admission together.
They include damage to a recorded cache and a retained copy with the
right length and mtime but the wrong content. Restoration can change
the destination before fast admission declines the restored bytes.

## Proof boundaries

The checks are separate. Admission sees symbolic manifest and rename
validation, zero, one or two sweep candidates, no warnings, and an
inspection summary with at most one changed file. The retry check starts
with an issued capability. It models reinspection and the final stat
independently. The environment check starts at decoded probe outcomes.
Kani treats the rename-veto atomic load sequentially. The input check
uses the ELF serial path with the stable-read, rename-unit and geometry
decisions supplied by the model. It bypasses the bulk inspection routes.
Timestamp precision, restored-output authentication, spare-note validation,
filesystem snapshots and digest results are service contracts. No equality
of arbitrary bytes follows from equality of finite hashes. These checks
do not establish collision resistance, OS behavior under concurrent writers,
completeness of the recorded dependencies or correctness of the eventual
patch. A Full verdict declines this fast path and can lead to another
independently checked strategy.
