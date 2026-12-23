# Shared by the local and nightly sweeps. Build outside the individual budgets.
build_fuzz_runners() {
    cargo build --locked --profile ci-test -p bald-test-support-fuzz --examples || return 1
    fuzz_bins="${CARGO_TARGET_DIR:-target}/ci-test/examples"
}

# The sweep lists harness names. During migration only the remaining scripts
# are launched through uv. Never fall back to a stale Rust executable.
fuzz_command() {
    local name=$1
    if [[ -f scripts/$name.py ]]; then
        runner=(uv run --managed-python --script "scripts/$name.py")
    else
        runner=("$fuzz_bins/$name")
    fi
}

# Run fuzzers concurrently: each is a chain of mostly single-threaded
# processes for a fixed wall-clock budget, so a serial sweep leaves cores idle.
# fuzz_start LABEL COMMAND... runs COMMAND in the background once fewer than
# $fuzz_jobs (FUZZ_JOBS, default nproc) are running; fuzz_finish waits for all
# and calls fuzz_report LABEL LOG STATUS COMMAND for each, in start order.
fuzz_jobs=${FUZZ_JOBS:-$(nproc 2>/dev/null || echo 4)}
fuzz_labels=()
fuzz_commands=()
fuzz_logs=
fuzz_start() {
    local label=$1; shift
    [ -n "$fuzz_logs" ] || fuzz_logs=$(mktemp -d "${TMPDIR:-/tmp}/bald-fuzz-sweep-XXXXXX")
    local i=${#fuzz_labels[@]}
    fuzz_labels+=("$label")
    fuzz_commands+=("$*")
    while [ "$(jobs -rp | wc -l)" -ge "$fuzz_jobs" ]; do wait -n || true; done
    ( "$@" > "$fuzz_logs/$i.log" 2>&1; echo $? > "$fuzz_logs/$i.status" ) &
}
fuzz_finish() {
    wait
    local i failed=0
    for i in "${!fuzz_labels[@]}"; do
        fuzz_report "${fuzz_labels[$i]}" "$fuzz_logs/$i.log" "$(cat "$fuzz_logs/$i.status")" \
            "${fuzz_commands[$i]}" || failed=1
    done
    rm -rf "$fuzz_logs"
    fuzz_labels=()
    fuzz_commands=()
    fuzz_logs=
    return $failed
}
