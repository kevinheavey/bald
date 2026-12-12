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
