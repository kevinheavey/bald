#!/usr/bin/env bash
# Refresh validation tools by default. Benchmark preparation is opt-in.
set -euo pipefail
cd "$(dirname "$0")/.."
usage() {
    echo "Usage: $0 [--validate|--extended|--bench|--diagnostic]" >&2
    exit 2
}
if (( $# > 1 )); then usage; fi
if (( $# == 0 )); then
    # A separate shell keeps errexit active. A failed download, compiler error
    # or busy Cargo lock must not prevent creation of a recovery environment.
    if ! timeout -k 5s 100s bash scripts/cloud-validation.sh; then
        echo "WARNING: incomplete validation setup. Retry with $0 --validate for a strict check." >&2
    fi
    exit 0
fi
case "$1" in
    --validate|--extended) exec bash scripts/cloud-validation.sh "$1" ;;
    --bench|--diagnostic) ;;
    *) usage ;;
esac

source scripts/cloud-bench-env.sh
# A caller's rustup override would take precedence over rust-toolchain.toml.
unset RUSTUP_TOOLCHAIN
bench=/workspace/bench-cloud
mkdir -p "$bench"
if [[ ${1:-} == --diagnostic && ! -r "$bench/run.py" ]]; then
    echo "Missing diagnostic runner at $bench/run.py" >&2
    exit 1
fi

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
    cargo +1.99.0 build --release --locked --bin rg
    export WILD_SAVE_BASE=$capture_dir/captures-debug
    cargo +1.99.0 build --locked --bin rg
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

# Check the host before spending time on release builds.
strace -qq -o /dev/null -- true
time bash scripts/cloud-bench-tools.sh
uv run --managed-python --no-project python - <<'PY'
import os
import sys
from pathlib import Path
sys.path.insert(0, "scripts")
import bench_host
bench_host.assert_output_space(Path("/workspace/bench-cloud"))
if len(os.sched_getaffinity(0)) < 4:
    raise SystemExit("The compact benchmark requires at least four allowed CPUs")
PY
time prepare
time uv run --managed-python --no-project python scripts/cloud-bench-validate.py

if [[ ${1:-} == --diagnostic ]]; then
    # Retain prior measurements even if the next run fails partway through.
    cd "$bench"
    if [[ -e results.json || -e summary.csv ]]; then
        previous=$(mktemp -d "$bench/previous-results.XXXXXXXX")
        for result in results.json summary.csv; do
            if [[ -e $result ]]; then cp -p "$result" "$previous/"; fi
        done
        echo "Saved previous results in $previous"
    fi
    exec uv run --managed-python --no-project python run.py
fi
