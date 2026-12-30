Keep raw logs, profiles, archives and other bulk output out of Git, and do not split archives to fit.

Before committing, use the following checks, including after rebasing or resolving conflicts. These rules supersede older handoff instructions.

- Run `scripts/check-before-commit.sh` and tests for the change. The full run includes warning-free release Clippy for all workspace targets and proof probes.
- Changes limited to Lean sources under `verification/` qualify for `scripts/check-before-commit.sh --lean-only` after staging. Verify the affected Lean modules too. Mixed changes require the full run.

The following publisher roles and rollup checks apply only to cloud swarms with explicitly assigned publishers. For ordinary work, follow the requested merge instructions. Pushing a branch does not arrange a handoff.

- Topic publishers integrating checked branches run `scripts/check-before-commit.sh --quick` on the combined tree, focused tests and affected Lean verification. Recheck affected or uncertain inputs here.
- The sole main publisher may merge a passing worker and topic batch while broad revalidation runs in the background. Run `scripts/check-before-commit.sh --quick` on the combined tree, test conflicts and new interactions, and verify newly affected Lean modules. Missing required worker or topic checks and known relevant failures block the merge. Use the worker checks for new work of your own.

Pin main and topic commits, use separate worktrees and build directories per topic, and record expensive checks on the tested tree. At main, reuse matching results. For previously checked work, uncertainty alone about indirect inputs does not block publication. Record deferred checks, their CI workflow or running verifier, and follow failures through repair. See [rollup verification](scripts/README.md#rollup-verification).

All modes keep the repository and formatting checks. Scheduled Linux workspace CI repeats the release checks on integrated changes.

New workspace members need `[lints] workspace = true`.

Do not add `Claude-Session` trailers to commit messages.

`clanker-docs/` records past findings and decisions, not complete rules: where a document is silent or out of date, decide from correctness and update it (see `clanker-docs/README.md`).
