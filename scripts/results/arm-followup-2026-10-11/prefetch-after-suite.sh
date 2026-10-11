#!/bin/bash
set -euo pipefail
while systemctl is-active --quiet bald-gains-suite-final; do sleep 5; done
test "$(systemctl show bald-gains-suite-final -p ExecMainStatus --value)" = 0
export PATH=/root/.cargo/bin:/root/.local/bin:$PATH
export CARGO_TARGET_DIR=/home/user/bald-arm-opt/target
cd /home/user/bald-arm-gains
uv run --python 3.13 python -c 'import json; r=json.load(open("/home/user/bald-arm-gains-evidence/suite-final.json")); assert r["complete"] and not r["failures"]'
patch -p1 < /home/user/bald-arm-gains-evidence/bald-arm-prefetch.patch
cargo test -p bald-parallel-write > /home/user/bald-arm-gains-evidence/prefetch-test.log 2>&1
cargo clippy -p bald-parallel-write --all-targets -- -D warnings > /home/user/bald-arm-gains-evidence/prefetch-clippy.log 2>&1
cargo build --release -p bald > /home/user/bald-arm-gains-evidence/prefetch-build.log 2>&1
cp /home/user/bald-arm-opt/target/release/bald /home/user/bald-arm-gains-evidence/bald-prefetch
uv run --python 3.13 python /home/user/bald-arm-gains-evidence/screen.py /home/user/bald-arm-gains /home/user/bald-arm-gains-evidence/bald-long-v3 /home/user/bald-arm-gains-evidence/bald-prefetch /home/user/reference/large-cpp/bench /home/user/bald-arm-gains-evidence/prefetch-lo.json --workload libmergedlo.so-release --rounds 16 > /home/user/bald-arm-gains-evidence/prefetch-lo.log 2>&1
