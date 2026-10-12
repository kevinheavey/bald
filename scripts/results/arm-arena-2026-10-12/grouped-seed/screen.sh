#!/bin/bash
set -euo pipefail
export PATH=/root/.cargo/bin:/root/.local/bin:$PATH
export CARGO_TARGET_DIR=/home/user/bald-arm-current-seed-target
while systemctl is-active --quiet bald-arm-current-seed-check; do sleep 5; done
cd /home/user/bald-arm-current-seed
mkdir -p /home/user/bald-arm-grouped-evidence
tar -cf /home/user/bald-arm-current-seed-evidence/final-source.tar Cargo.lock crates/bald-input-storage/Cargo.toml crates/bald-input-storage/src/lib.rs crates/bald-native-runtime/src/lib.rs
python3 /home/user/bald-arm-grouped-seed.py
cargo fmt --all
cargo test -p bald-input-storage -p bald-memory-advice -p bald-pool > /home/user/bald-arm-grouped-evidence/tests.log 2>&1
cargo clippy -p bald-input-storage -p bald-native-runtime --all-targets -- -D warnings > /home/user/bald-arm-grouped-evidence/clippy.log 2>&1
cargo build --release -p bald > /home/user/bald-arm-grouped-evidence/build.log 2>&1
cp "$CARGO_TARGET_DIR/release/bald" /home/user/bald-arm-grouped-evidence/bald-candidate
touch crates/bald-input-storage/src/lib.rs crates/bald-native-runtime/src/lib.rs crates/bald-memory-advice/src/lib.rs
cargo build --release -p bald > /home/user/bald-arm-grouped-evidence/forced-build.log 2>&1
cmp "$CARGO_TARGET_DIR/release/bald" /home/user/bald-arm-grouped-evidence/bald-candidate > /home/user/bald-arm-grouped-evidence/forced-identical.txt
cd /home/user/reference/large-cpp/bench/libmergedlo.so-release
strace -f -e trace=mmap,madvise -o /home/user/bald-arm-grouped-evidence/trace.log /home/user/bald-arm-grouped-evidence/bald-candidate @rsp -o /home/user/bald-arm-grouped-evidence/trace.out --no-fork
python3 - <<'PY'
from pathlib import Path
s=Path('/home/user/bald-arm-grouped-evidence/trace.log').read_text();assert sum('67108864, MADV_HUGEPAGE' in line for line in s.splitlines())>=2, 'No advised 64-MiB worker seed groups observed'
Path('/home/user/bald-arm-grouped-evidence/trace.out').unlink()
PY
uv run --python 3.13 python /home/user/bald-lo-evidence/run-fixed.py /home/user/bald-arm-current-seed --inputs /home/user/reference/large-cpp/bench --bald /home/user/bald-arm-grouped-evidence/bald-candidate --rival control=/home/user/bald-arm-current-seed-evidence/bald-control --rival outlined=/home/user/bald-arm-current-seed-evidence/bald-candidate --reference /root/.rustup/toolchains/1.99.0-aarch64-unknown-linux-gnu/lib/rustlib/aarch64-unknown-linux-gnu/bin/gcc-ld/ld.lld --workload libmergedlo.so-release --workload clang-release --filesystem ext4 --settle 1.5 --output-root /home/user/bald-arm-grouped-evidence/screen-out --json /home/user/bald-arm-grouped-evidence/screen.json > /home/user/bald-arm-grouped-evidence/screen.log 2>&1
