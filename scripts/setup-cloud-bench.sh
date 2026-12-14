#!/usr/bin/env bash
# Refresh the compact benchmark snapshot, including full functional validation.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/cloud-bench-env.sh
export BALD_REFERENCE=/workspace/reference
mkdir -p /workspace/bench-cloud

prepare() (
    scripts/update-benchmark-linkers.sh
    # The October snapshot redirected these caches into ephemeral storage.
    for cache in target/debug target/release/deps; do
        if [[ -L $cache && ! -e $cache && $(readlink "$cache") == /tmp/bald-cpu-build-caches-*/* ]]; then
            mv -Tn "$cache" "$cache.old-tmp-link"
            mkdir "$cache"
        fi
    done
    scripts/build-release.sh -p bald -j 4
    # Independent Cargo targets share the four-CPU budget. Drain both on failure.
    BALD_WILD_REPO="$BALD_REFERENCE/wild" BALD_WILD_BUILD_JOBS=2 \
        scripts/build-reference-linker.sh wild &
    wild=$!
    BALD_MOLD_REPO="$BALD_REFERENCE/mold" BALD_MOLD_BUILD_JOBS=2 \
        scripts/build-reference-linker.sh mold &
    mold=$!
    status=0
    wait "$wild" || status=$?
    wait "$mold" || status=$?
    if (( status )); then return "$status"; fi

    OMP_THREAD_LIMIT=4 scripts/bench-setup.sh --synthetic-only
    if [ -s /workspace/bench-cloud/ripgrep-release-capture.txt ] && [ -s /workspace/bench-cloud/ripgrep-debug-capture.txt ] && \
       [ -f "$(cat /workspace/bench-cloud/ripgrep-release-capture.txt)" ] && \
       [ -f "$(cat /workspace/bench-cloud/ripgrep-debug-capture.txt)" ]; then
        echo 'Existing ripgrep captures retained.'
        return 0
    fi
    cd /workspace/reference/ripgrep
    # A fresh target forces both linker invocations without cleaning existing builds.
    capture_dir=$(mktemp -d /workspace/bench-cloud/ripgrep.XXXXXXXX)
    export RUSTFLAGS='-Clinker=clang -Clink-arg=--ld-path=/workspace/reference/wild/target/release/wild'
    export CARGO_TARGET_DIR="$capture_dir/target"
    export WILD_SAVE_BASE=$capture_dir/captures-release
    cargo build --release --locked --bin rg
    export WILD_SAVE_BASE=$capture_dir/captures-debug
    cargo build --locked --bin rg
    uv run --managed-python --no-project python - "$capture_dir" <<'PY'
from pathlib import Path
import sys
sys.path.insert(0, '/workspace/bald/scripts')
import bench_rwargs
root = Path('/workspace/bench-cloud')
for mode in ['release', 'debug']:
    choices = list((Path(sys.argv[1])/f'captures-{mode}').glob('*/run-with'))
    capture = max(choices, key=lambda path: len(bench_rwargs.load(str(path))))
    (root/f'ripgrep-{mode}-capture.txt').write_text(str(capture)+'\n')
    print(mode, capture)
PY
)

time bash scripts/cloud-bench-tools.sh
time prepare
time uv run --managed-python --no-project python scripts/cloud-bench-validate.py
