#!/bin/bash
set -euo pipefail
export PATH=/root/.cargo/bin:/root/.local/bin:$PATH
export CARGO_TARGET_DIR=/home/user/bald-arm-current-seed-target
while systemctl is-active --quiet bald-arm-20261013-nul-qualify; do sleep 5; done
r=/home/user/bald-arm-20261013-evidence
cd /home/user/bald-arm-20261013
mkdir -p crates/bald-input-name/tests
cp /home/user/bald-arm-20261013-guard-page.rs crates/bald-input-name/tests/guard_page.rs
cargo test -p bald-input-name > "$r/nul-final-tests.log" 2>&1
cargo clippy -p bald-input-name --all-targets -- -D warnings > "$r/nul-final-clippy.log" 2>&1
touch crates/bald-input-name/src/lib.rs
cargo build --release -p bald > "$r/nul-forced-build.log" 2>&1
cmp "$CARGO_TARGET_DIR/release/bald" "$r/bald-nul" > "$r/nul-forced-identical.txt"
cp "$r/nul-base.rs" crates/bald-input-name/src/lib.rs
cp crates/bald-output-policy/src/output.rs "$r/stream-base.rs"
python3 /home/user/bald-arm-20261013-stream.py
cargo fmt -p bald-output-policy
cargo test -p bald-output-policy > "$r/stream-tests.log" 2>&1
cargo clippy -p bald-output-policy --all-targets -- -D warnings > "$r/stream-clippy.log" 2>&1
cargo build --release -p bald > "$r/stream-build.log" 2>&1
cp "$CARGO_TARGET_DIR/release/bald" "$r/bald-stream"
uv run --python 3.13 python /home/user/bald-arm-arena-evidence/screen-equal-labels.py /home/user/bald-arm-20261013 "$r/bald-control" "$r/bald-stream" /home/user/reference/large-cpp/bench "$r/stream-screen.json" --rounds 8 --workload tensorflow-debug --workload chrome-debug-arm64 > "$r/stream-screen.log" 2>&1
