Keep raw logs, profiles, archives and other bulk output out of Git, and do not split archives to fit.

Before committing, use the following checks, including after rebasing or resolving conflicts. These rules supersede older handoff instructions.

- Workers run `scripts/check-before-commit.sh` and tests for the change. The full run includes warning-free release Clippy for all workspace targets, proof probes and the Kani compile check.
- Workers changing only Lean sources under `verification/` may stage the changes and run `scripts/check-before-commit.sh --lean-only` plus verification of the affected Lean modules. Mixed changes require the full run.
- Topic and main publishers integrating checked branches run `scripts/check-before-commit.sh --quick` on the combined tree plus relevant focused tests and affected Lean verification. Run the worker checks for new work of your own.

For rollups, pin the main and topic commits, use separate worktrees and build directories per topic, and record expensive verification on the tested tree. The main publisher takes the first verified batch and checks the combined tree. Reuse a result only when all its inputs are demonstrably unchanged. Rerun affected or uncertain checks. See [rollup verification](scripts/README.md#rollup-verification).

All modes keep the repository and formatting checks. Scheduled Linux workspace CI repeats the release checks on integrated changes.

New workspace members need `[lints] workspace = true`.

Do not add `Claude-Session` trailers to commit messages.

`clanker-docs/` records past findings and decisions, not complete rules: where a document is silent or out of date, decide from correctness and update it (see `clanker-docs/README.md`).
