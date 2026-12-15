# Fast relink cache admission

Run `python3 verification/link_cache.py` on Linux x86-64 with Rust 1.100
and standalone Kani 0.68.0. Use `--harness NAME` for a single Kani check.
The [driver](../verification/link_cache.py) takes the Rust items from the
current checkout and compiles them in a temporary proof crate. There are
no added release instructions. The source list in `generate` identifies
the exact production bodies used.

## What the decisions establish

* [Admission](../verification/link_cache.rs) calls
  `foreign_relink_within → prove → prove_inputs`. The oracle gives necessary
  and sufficient conditions for each of Full, Null and Changed. All four
  current and recorded command hashes are symbolic 64-bit values. The
  production argument selector applies the rename veto. A nonzero exact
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
* [Input check](../verification/link_cache_input.rs) runs the real serial
  sweep on one file or directory plus one negative dependency, then
  `inspect_candidate` on any candidate. It checks the exact classification
  as unchanged, timestamp repair, patch or refusal. Sizes and file
  timestamps range over their native widths. The read length is separate
  from the stat length. A new file at the previously missing path refuses
  reuse. A directory needs a known matching listing hash. The production
  digest fold maps any 128-bit hash to a nonzero record.
* [Retry](../verification/link_cache_retry.rs) consumes an actual
  `ReplaceRetry`. The admission harness checks issuance only for one
  observed candidate after the other gates pass and a patch proof fails,
  with an incremental cache, no positional rename and no null-only flag.
  A missing cache or a distinct loaded instance with identical generation
  bytes cannot consume it. A changed or unreadable file identity after
  reinspection forces a full verdict.
* [Cache state](../verification/link_cache_state.rs) checks
  `open_loaded_cache` against arbitrary device and inode changes between
  loading the cache and opening it for update. It also checks
  `valid_notes` with one file note and two independently valid, invalid,
  matching or unrelated paths. If the environment flag is set, at least
  one probe must be present and every probe must match.

The [native positional check](../verification/link_cache_graph.rs) runs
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
