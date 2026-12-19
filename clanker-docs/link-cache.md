# Fast relink cache admission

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
