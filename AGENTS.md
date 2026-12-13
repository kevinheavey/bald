Keep raw logs, profiles, archives and other bulk output out of Git, and do not split archives to fit.

Before committing, run `scripts/check-crate-size.py`, `scripts/check-wildcard-imports.py`, `scripts/check-path-attributes.py`, `scripts/check-env-reads.py`, `scripts/check-pub-use.py`, `scripts/check-rayon-in-once.py`, `scripts/check-git-size.py` and `cargo clippy --release --workspace --all-targets` (it must finish without warnings; it also compiles every test target).

For Rust API changes, check `workspace.metadata.dejasu.external-api` in the root Cargo.toml. Preserve compatibility for those supported libraries. For internal crates, migrate callers and remove superseded APIs directly instead of deprecating them. Check published versions and update dependency requirements and lockfiles as needed.

New workspace members need `[lints] workspace = true`.

Do not add `Claude-Session` trailers to commit messages.

`clanker-docs/` records past findings and decisions, not complete rules: where a document is silent or out of date, decide from correctness and update it (see `clanker-docs/README.md`).
