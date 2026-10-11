#!/usr/bin/env bash
# Rebuild the compact corpus and reference binaries in this prepared workspace.
set -euo pipefail
source /workspace/tooling/bald-env.sh
cd /workspace/bald
export BALD_REFERENCE=/workspace/reference
scripts/update-benchmark-linkers.sh
rustup toolchain install 1.98.0 --profile minimal
scripts/build-release.sh -p bald
BALD_WILD_REPO="$BALD_REFERENCE/wild" scripts/build-reference-linker.sh wild
BALD_MOLD_REPO="$BALD_REFERENCE/mold" BALD_MOLD_TOOLCHAIN=1.99.0 \
    scripts/build-reference-linker.sh mold
uv run --managed-python --no-project python - <<'PY'
from pathlib import Path
source = Path('/workspace/bald/scripts/bench-setup.sh').read_text()
subset = source.split('# --- W10: ripgrep DEBUG link')[0]
Path('/workspace/bench-cloud/prepare-synthetic.sh').write_text(subset)
PY
bash /workspace/bench-cloud/prepare-synthetic.sh
cd /workspace/reference/ripgrep
export RUSTFLAGS='-Clinker=clang -Clink-arg=--ld-path=/workspace/reference/wild/target/release/wild'
export CARGO_TARGET_DIR=/workspace/reference/ripgrep-target
export WILD_SAVE_BASE=/workspace/bench-cloud/captures-release
cargo build --release --locked --bin rg
export WILD_SAVE_BASE=/workspace/bench-cloud/captures-debug
cargo build --locked --bin rg
uv run --managed-python --no-project python - <<'PY'
from pathlib import Path
import sys
sys.path.insert(0, '/workspace/bald/scripts')
import bench_rwargs
root = Path('/workspace/bench-cloud')
for mode in ['release', 'debug']:
    choices = list((root/f'captures-{mode}').glob('*/run-with'))
    capture = max(choices, key=lambda path: len(bench_rwargs.load(str(path))))
    (root/f'ripgrep-{mode}-capture.txt').write_text(str(capture)+'\n')
    print(mode, capture)
PY
printf 'Benchmark assets ready. Run /workspace/bench-cloud/run.py after all builds finish.\n'
