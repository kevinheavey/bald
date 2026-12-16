# Dependency coverage for static histories

The [history driver](../verification/link_history.py) checks the cache
published by each successful warm invocation while the original files and
their filesystem identities still exist. This includes full links, null
hits, patches, replacements and successful recovery after stale artifacts.
A rejected revision makes no claim about a new manifest.

## Two ways to record an input

* The [native check](../verification/link_dependencies.py) reads the notes
  from the cache bytes, validates their checksum and checks exact set
  equality against the object and archive arguments. This includes losing
  definitions, unused sections and the entire archive even when a regular
  object supplies the winner. Each path needs one note with the current
  size, mtime and folded XXH3-128 content hash. A nonzero stamp must agree
  with the inode and ctime. Zero requests conservative reinspection.
  The fixture requires no missing paths or environment probes. When
  present, the positional rename list must match the input order. An empty
  list prevents a positional rename for this nonempty command.
* A script passed with `-T` contributes its path and file contents to the
  command hashes. The checker independently computes both the strict
  and rename hashes, using the captured argv, linker identity, script
  bytes, working directory, umask, incremental layout and cache
  namespace. A direct input
  contributes a positional marker to the rename hash. The GC option
  and an inline `--defsym` assignment remain in both hashes.

In-memory controls substitute another name for a required object or
archive and change its content hash separately. Each mutation receives a
fresh note checksum so that rejection must come from the dependency
comparison. Script controls omit the auxiliary contribution or change a
digit at the same path.

## What Lean establishes

The native checker saves the validated paths beside each successful
snapshot. [Replay](../verification/LinkHistoryAudit.lean) parses the command
independently and checks the paths cover all regular objects and the
archive. One negative control drops every note except the entry object.

[dependencies_suffice](../verification/LinkDependencies.lean) proves that
two invocations with the same arguments, file results on these paths and
script result decode identically for any observed image and external cache.
Any other file may change or disappear. Conversely, `dependencies_required`
proves that every object, archive and script named by the command must
be readable for successful input reconstruction.

The theorem assumes agreement of the actual file reads. The native checks
establish agreement of recorded metadata and finite hashes on the tested
revisions. They do not prove collision resistance, concurrent filesystem
behavior, the correctness of arbitrary cache headers or that every Rust
invocation records its dependencies. The exercise uses the
[static command subset](../verification/LinkConfig.lean) with files below
4 MiB. Thin archives, file searches, nested scripts and indirect probes
are outside this subset.

Run the [history reproduction](link-history.md#reproduction) with
`--manifest` or `--lean`, or run `scripts/check-relr-proof.sh --images`.
The native dependency comparison needs GNU readelf, Linux
`/proc/self/status` and `libxxhash.so.0` exporting `XXH3_128bits`.
