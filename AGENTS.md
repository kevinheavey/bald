Keep raw logs, profiles, archives and other bulk output out of Git, and do not split archives to fit.

Before committing, run `scripts/check-crate-size.py`, `scripts/check-wildcard-imports.py`, `scripts/check-path-attributes.py`, `scripts/check-include-macros.py`, `scripts/check-env-reads.py`, `scripts/check-pub-use.py`, `scripts/check-rayon-in-once.py`, `scripts/check-publish-deps.py`, `scripts/check-git-size.py`, `scripts/check-lockfiles.py`, `scripts/check-format.py`, `scripts/check-kani-plan.sh`, `scripts/check-kani-compile.py` and `cargo clippy --release --workspace --all-targets` (it must finish without warnings; it also compiles every test target). `scripts/check-before-commit.sh` runs all of them.

New workspace members need `[lints] workspace = true`.

Do not add `Claude-Session` trailers to commit messages.

`clanker-docs/` records past findings and decisions, not complete rules: where a document is silent or out of date, decide from correctness and update it (see `clanker-docs/README.md`).
