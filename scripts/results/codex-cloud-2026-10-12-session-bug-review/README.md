# Session correctness review — 2026-10-12

Reviewed the effective source changes from the 21 commits on
`perf/cloud-bench-runtime` merged into main by `e5852887f`, including their
interactions with main's concurrent changes. Scope included package runtime
selection, static/dynamic plugin handoff, argument ownership and executable-name
routing, nested absolute paths, caller-owned single-worker pools, bounded byte
searches, and CPU-feature dispatch. Benchmark timing claims remain scoped to
the exact source and executable receipts in their original reports.

## Confirmed bug: response streams were consumed twice

The static frontend expanded response files, then its loader callback executed
`bald-dynamic` with the original OS argv. The companion expanded those response
files again. With a GCC LTO invocation supplied as `bald @/dev/stdin`, the first
process consumed stdin and the companion received no arguments:

```text
bald-dynamic: exit 0, executable produced
bald: exit 1, bald: error[invalid-invocation]: no input files
```

The same reopening can hang on a FIFO with a single writer or use different
arguments if a response file changes between the two reads. The bug originated
in the static companion handoff added in `59e22571e` and remained in the merged
source. The reproduction used the frozen `9c3014b2d` release pair; that callback
was unchanged in the merge.

The fix retains the static frontend's already-owned argument buffers for its
one-shot process lifetime, without copying tokens at ordinary startup. Only a
plugin handoff serializes the expanded tokens into an anonymous descriptor. The
companion restores those tokens directly, without response expansion, and
closes the descriptor before linking or forking. Original argv[0] is preserved.
This avoids exec's argument-size limit. Kernels or policies without memfd use
an unlinked temporary file. No response quoting, static PIE, CPU dispatch, or
installation policy changes are required.

## Validation

- 112 targeted tests passed; one SHA test remained intentionally ignored.
- The replay test preserves empty tokens, quoting, a literal @file, argv[0],
  and a token larger than 3 MiB; truncated or invalid UTF-8 streams are rejected.
- Root all-target Clippy with warnings denied passed.
- Ordinary Cargo-install checks passed for the default pair, explicit dynamic
  runtime, missing static SDK, debug builds, and cross-build policy.
- Ordinary locked release build succeeded; final refreshed release pair passed
  static PIE/dynamic companion checks, GCC LTO, LLVMgold, full/thin LLVM LTO,
  fork completion and missing-companion errors.
- Streamed stdin/FIFO handoffs passed with and without fork. A 2.4 MiB response
  stream, mixed-case lld-link argv[0], and wasm-ld LLVM LTO routing passed.
- The anonymous-file fallback passed with memfd_create deliberately blocked by
  a child-only seccomp filter. A link with closed stdin also passed.
- Formatting, crate-size (615 crates), wildcard-import and patch-whitespace
  checks passed. Release receipts and the exact tested patch are archived.

No additional confirmed defect was found in the reviewed CPU guards, byte-search
bounds, argument fast paths, or pool-lifetime changes. This is a review and
focused regression check, not an exhaustive proof or a new performance campaign.

## Integration onto current main

Main advanced to `38260764a` during the review, adding an ARM-only merge-route
qualification and its evidence. The fix rebased without conflicts. The release
receipts above were built from `e5852887f` plus `tested-source.patch`; the new
ARM conditional retains the same branch on this x86-64 validation host. After
rebasing, the combined source passed 15 focused merge-dedup, response
and handoff tests, root all-target Clippy, formatting and repository checks.
The added ARM route was not benchmarked or independently qualified by this review.
