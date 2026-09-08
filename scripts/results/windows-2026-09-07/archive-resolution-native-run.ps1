$ErrorActionPreference = 'Stop'
Set-Location C:\src\bald-perf
. .\scripts\windows-env.ps1 -Quiet
if (git status --porcelain) { throw 'Isolated checkout is not clean' }
if ((git rev-parse HEAD) -ne '1568e33e4a35cbf1ca9ac5bad9c985d6b2e1d93c') { throw 'Unexpected starting revision' }
git fetch C:\Users\Administrator\archive-cache-source.bundle HEAD
if ($LASTEXITCODE) { exit $LASTEXITCODE }
git merge --ff-only FETCH_HEAD
if ($LASTEXITCODE) { exit $LASTEXITCODE }
if ((git rev-parse HEAD) -ne 'd019187d01711038e3aaace77243c9f48d167abe') { throw 'Unexpected candidate revision' }
$env:CARGO_TARGET_DIR = 'C:\Users\Administrator\bald-results\archive-cache-build'
if (Test-Path $env:CARGO_TARGET_DIR) { throw 'Candidate build directory already exists' }
cargo clippy --locked -p bald-pe-driver --all-targets -- -D warnings
if ($LASTEXITCODE) { exit $LASTEXITCODE }
cargo test --locked -p bald-pe-driver --lib
if ($LASTEXITCODE) { exit $LASTEXITCODE }
cargo test --locked -p bald --test pe --test pe_archives_comdat --test pe_arm64 --test pe_core_runtime --test pe_exports --test pe_gc --test pe_imports --test pe_options_debug --test pe_runtime --test pe_icf --test pe_compat
if ($LASTEXITCODE) { exit $LASTEXITCODE }
cargo build --locked --release -p bald
if ($LASTEXITCODE) { exit $LASTEXITCODE }
uv run --python 3.13 C:\Users\Administrator\compress-godot-retained.py
if ($LASTEXITCODE) { exit $LASTEXITCODE }
uv run --python 3.13 C:\Users\Administrator\paired-diagnostic.py blender d019187d01711038e3aaace77243c9f48d167abe
exit $LASTEXITCODE
