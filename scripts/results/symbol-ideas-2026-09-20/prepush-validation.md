# Final pre-push validation

The qualified PGO executable is unchanged: `1122d692934d889869f19274be89f69f17a8459ad6b973ef702b37ef0ddf44e6`.
File-size and crate-size guards, formatting, staged whitespace checks, workspace
Clippy (earlier review), profile storage tests and source-key validation pass.
The prior 144-link corpus correctness qualification remains applicable.

The standard validation runner exposed two failures already present on unchanged
HEAD `a785bf7d3112000fecccceb79a2ab2ba9b111aa9`:

- `pe_options_debug`: `lto::thinlto_cache_reuses_objects_across_parallel_and_edited_links`.
  Reproduced on current source on ext4 and tmpfs, and in a separate HEAD checkout.
- `bald-layout-types`: `placement_target_tests::grouping_adds_at_most_two_words_to_the_flat_layout`.
  Reproduced in a separate HEAD checkout with an independent target directory.

After confirming the first failure, the workspace suite was run with
`--no-fail-fast` and only that test filtered out: 1547 reported passes,
1 failure (the second case above), 3 ignored and 1 filtered.
There were 88 explicit environment/platform skip messages; reported passes
include skip-passing bodies and do not imply all platform runtime tests executed.
The complete log and both baseline failure logs are retained alongside this note.
No test assertion or production behavior was changed to suppress these failures.

An inherited `DEBUGINFOD_URLS` made LLVM disassembly wait for a remote debug
server. The standard runner now disables that lookup for local fixtures.
The initial run was interrupted; a subsequent baseline comparison also required
clearing shared test build artifacts and rebuilding the native LTO helper.
The final workspace log is from the clean current-source run, not those aborted
or setup-failure attempts. This is not a claim that the full suite is green.

Thirteen historical archives totaling 450,408,594 bytes were removed at the
user's request. Recovery hashes and Git revision are recorded in
`../removed-artifacts-2026-09-20.json`; Git history was not rewritten.
