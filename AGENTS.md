Do not edit `AGENTS.md` without explicit human approval.

Keep raw logs, profiles, archives and other bulk output out of Git, and do not split archives to fit.

Before committing, run `scripts/check-before-commit.sh` and tests for the change. Repeat after rebasing or resolving conflicts. Release Clippy must pass without warnings for all workspace targets.

If only Lean sources under `verification/` changed, stage them and run `scripts/check-before-commit.sh --lean-only` instead of the full check. Verify the affected Lean modules too.

New workspace members need `[lints] workspace = true`.

Do not add `Claude-Session` trailers to commit messages.

`clanker-docs/` records past findings and decisions, not complete rules: where a document is silent or out of date, decide from correctness and update it (see `clanker-docs/README.md`).
