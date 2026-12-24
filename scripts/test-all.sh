#!/usr/bin/env bash
# One entry point for the validation set.
#
# Default: the full cargo test suite with a SKIP CENSUS listing the tests that
# bailed early ("skipping: ..."), which would otherwise pass silently.
#
# --full additionally runs the native and cross-architecture differential
# sweeps, fuzzers, the incremental soak, and the self-host build (bald links
# bald, byte-identical to the reference link).
# CI can run the release checks, workspace tests, and deep tests independently.
#
# BALD_SKIP_ALLOWLIST=FILE (.github/skips/) makes a skip an error unless a
# regular expression in FILE matches its message: CI sets it, so a tool that
# goes missing there, or a new test that needs one, fails the job.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
# Every redirect from /dev/null fails once something replaces it with a
# regular file: test binaries then fail to start and tools look missing.
if [ ! -c /dev/null ]; then
  echo "error: /dev/null is not a character device; restore it (as root: rm -f /dev/null && mknod -m 666 /dev/null c 1 3)" >&2
  exit 2
fi

# Tests inspect local fixtures; inherited debug servers can stall objdump.
export DEBUGINFOD_URLS=

# As in .cargo/config.toml: tests compare links, not their times.
export BALD_INTERNAL_REPLACE_SPACING=0
# As in .cargo/config.toml: layouts compared with other linkers' have no slack.
export BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL=0
# CI pins Node 24; older V8 rejects the wasm64 table and memory limits.
[ ! -x /opt/node24/bin/node ] || export PATH="/opt/node24/bin:$PATH"
# PE harnesses find MinGW ld on PATH; Ubuntu's lacks 2.44's layout and i386pe scripts.
PINNED_MINGW_LD=${BALD_REFERENCE_MINGW_LD:-${BALD_TEST_PREFIX:-/opt/bald-test}/binutils-2.44-x86_64-w64-mingw32/bin/x86_64-w64-mingw32-ld}
[ ! -x "$PINNED_MINGW_LD" ] || export PATH="$(dirname "$PINNED_MINGW_LD"):$PATH"

# Keep orphaned linker cleanup processes out of a container's PID 1.
# The launcher leaves the production fork and teardown paths unchanged.
if [ "$(uname -s)" = Linux ] && [ "${BALD_TEST_SUBREAPER:-}" != 1 ]; then
    exec uv run --managed-python --script scripts/test-subreaper.py bash scripts/test-all.sh "$@"
fi

MODE=${1:-}
[ "$#" -eq 0 ] || shift
release_suite=all
validation_inputs=
case "$MODE" in
    --release-checks)
        release_suite=${1-all}
        if [[ ! $release_suite =~ ^(all|harnesses|binaries|prebuilt)$ || $# -gt 2 || ( $# -eq 2 && $release_suite != prebuilt ) ]]; then
            echo "usage: $0 --release-checks [all|harnesses|binaries|prebuilt [validation-inputs-dir]]" >&2
            exit 2
        fi
        # The ELF job checks the package graph and supplies the verified helper.
        if [ "$#" -eq 2 ]; then
            validation_inputs=$2
            if [ ! -s "$validation_inputs/libbald-lto.so" ]; then
                echo "Missing verified helper: $validation_inputs/libbald-lto.so" >&2
                exit 1
            fi
        fi ;;
    --deep-tests)
        if [[ $# -gt 1 || ( $# -eq 1 && $1 != prebuilt ) ]]; then
            echo "usage: $0 --deep-tests [prebuilt]" >&2
            exit 2
        fi ;;
    ""|--full|--workspace-tests) ;;
    *) echo "usage: $0 [--full|--release-checks [all|harnesses|binaries|prebuilt [validation-inputs-dir]]|--workspace-tests [cargo test options]|--deep-tests [prebuilt]]" >&2; exit 2 ;;
esac
# Per-fuzzer budget in the --full sweep. Short by default so the gate stays
# runnable; raise it for a real soak (FUZZ_SECS=300 scripts/test-all.sh --full).
FUZZ_SECS=${FUZZ_SECS:-20}
# Each fuzzer's default seed unless FUZZ_SEED is set (to explore other cases).
# CI sets it from the run, so that each run tries new cases.
# FUZZ_JOBS (default: the core count) fuzzers run at once.
fuzz_seed=(${FUZZ_SEED:+"$FUZZ_SEED"})

TEST_TMPDIR_BASE=
release_section=
release_section_start=0
report_release_section() {
    [ -n "$release_section" ] || return 0
    local elapsed=$((SECONDS - release_section_start))
    printf 'Timing: %s: %ds\n' "$release_section" "$elapsed"
    if [ -n "${GITHUB_STEP_SUMMARY:-}" ]; then
        printf -- '- %s: %ds\n' "$release_section" "$elapsed" >> "$GITHUB_STEP_SUMMARY"
    fi
}

start_release_section() {
    if [ "$MODE" = "--release-checks" ]; then
        report_release_section
        release_section=$1
        release_section_start=$SECONDS
    fi
    echo "== $1 =="
}

cleanup_test_all() {
    local status=$?
    report_release_section
    [ -z "$TEST_TMPDIR_BASE" ] || rm -rf -- "$TEST_TMPDIR_BASE"
    return "$status"
}
trap cleanup_test_all EXIT
source scripts/test-tmpdir.sh
select_test_tmpdir || exit 1

# The cargo test arguments that run the doctests of the packages "$@" selects,
# one per line; fails if "$@" selects targets other than doctests. A
# workspace-wide run names only the packages whose sources have doc code
# blocks: rustdoc on all 1,300 crates takes minutes for 30 doctests.
doctest_args() {
    local arg exclude_next=0 explicit=0
    local -a args=() excluded=()
    for arg in "$@"; do
        if [ "$exclude_next" = 1 ]; then
            excluded+=("$arg")
            exclude_next=0
            continue
        fi
        case $arg in
            --lib|--bin|--bin=*|--bins|--test|--test=*|--tests) return 1 ;;
            --workspace|--all) ;;
            --exclude) exclude_next=1 ;;
            --exclude=*) excluded+=("${arg#--exclude=}") ;;
            -p|-p?*|--package|--package=*) explicit=1; args+=("$arg") ;;
            *) args+=("$arg") ;;
        esac
    done
    if [ "$explicit" = 0 ]; then
        local package
        while IFS= read -r package; do
            [[ " ${excluded[*]-} " == *" $package "* ]] || args+=(-p "$package")
        done < <(grep -rlE '^[[:space:]]*(//[/!].*```|#!?\[.*doc *= *include_str)' crates/*/src | cut -d/ -f2 | sort -u)
    fi
    printf '%s\n' ${args[@]+"${args[@]}"}
}

workspace_tests() {
    echo "== test suite =="
    # cargo nextest runs each test in its own process, all binaries in one pool;
    # .config/nextest.toml sets test groups, retries and the CI profile
    # (NEXTEST_PROFILE=ci). Its JUnit report keeps every test's output.
    local started
    started=$(date +%s)
    cargo nextest run --cargo-profile ci-test --locked --no-fail-fast "$@"
    local suite_rc=$?

    # nextest does not run doctests. Cargo rejects --doc beside target selections.
    local doc_args
    if doc_args=$(doctest_args "$@"); then
        echo
        echo "== doctests =="
        # macOS's bash 3.2 has no mapfile, and calls an empty array unbound.
        local -a args=()
        local line
        while IFS= read -r line; do [ -z "$line" ] || args+=("$line"); done <<< "$doc_args"
        cargo test --profile ci-test --locked --no-fail-fast --doc --quiet ${args[@]+"${args[@]}"} || suite_rc=$?
    fi

    echo
    echo "== skip census =="
    local -a allowlist=()
    [ -z "${BALD_SKIP_ALLOWLIST:-}" ] || allowlist=(--allowlist "$BALD_SKIP_ALLOWLIST")
    local census_rc=0
    uv run --managed-python --script scripts/test-skip-census.py --not-before "$started" \
        ${allowlist[@]+"${allowlist[@]}"} || census_rc=$?

    if [ "$suite_rc" -ne 0 ]; then
        echo
        echo "SUITE FAILED (exit $suite_rc)"
        return "$suite_rc"
    fi
    return "$census_rc"
}

# Stages of the sweeps below that could check nothing on this host.
stages_not_run=()
# stage_passed LABEL LOG STATUS: whether a stage's exit status and output are
# acceptable. A stage that can check nothing here says why and exits 77.
stage_passed() {
    local label=$1 log=$2 status=$3
    if [ -n "${BALD_SKIP_ALLOWLIST:-}" ] &&
        ! uv run --managed-python --script scripts/test-skip-census.py --log "$log" \
            --allowlist "$BALD_SKIP_ALLOWLIST" >/dev/null; then
        return 1
    fi
    if [ "$status" = 77 ]; then
        stages_not_run+=("$label")
        grep -q "^ *skipping: " "$log" || { echo "$label exited 77 without saying why"; return 1; }
        return 0
    fi
    [ "$status" = 0 ]
}
# run_stage TITLE COMMAND...: one stage by itself.
run_stage() {
    local title=$1 log status=0 passed=0
    shift
    echo "== $title =="
    log=$(mktemp)
    "$@" 2>&1 | tee "$log"
    status=${PIPESTATUS[0]}
    stage_passed "$title" "$log" "$status" || passed=1
    rm -f "$log"
    echo
    return "$passed"
}

linux_portability_tests() {
    if [ "$(uname -s)" = Linux ]; then
        echo "== required cross-format portability regressions =="
        cargo test --locked -p bald-test-support-drivers --test linux_portability -- --ignored --nocapture || return
        echo
    fi
}

if [ "$MODE" = "--workspace-tests" ]; then
    export BALD_REQUIRE_NATIVE_LTO=1
    # Prepare snapshots under the same tool PATH that Cargo sees when running the tests.
    if [ "${1:-}" = --no-run ]; then
        cargo test --profile ci-test --locked "$@"
        exit $?
    fi
    # The portability checks reuse the workspace test build.
    workspace_tests "$@"
    workspace_rc=$?
    if [ "$#" -eq 0 ]; then
        linux_portability_tests || exit 1
    fi
    exit "$workspace_rc"
fi

if [ "$MODE" = "--deep-tests" ]; then
    if [ "${1-}" = prebuilt ]; then
        # Deep validation verifies and shares these exact files across jobs.
        if [ ! -x target/release/bald ] || [ ! -s target/ci-test/libbald-lto.so ]; then
            echo "Missing prebuilt Bald or native LTO helper" >&2
            exit 1
        fi
    else
        cargo build --release --locked -p bald || exit 1
        cargo run --quiet --locked -p bald-lto-build -- || exit 1
    fi
    export BALD_REQUIRE_NATIVE_LTO=1
else

if [[ "$release_suite" != binaries && "$release_suite" != prebuilt ]]; then
start_release_section "tooling regression tests"
cargo test --locked -p bald-test-support-python --test tooling -- --ignored --skip guards::duplicates || exit 1
echo

guard_dir=$(mktemp -d)
guard_titles=(
    "ELF verifier type check"
    "Rust crate-size guard"
    "Wildcard-import guard"
    "Rust path-attribute guard"
    "Rust include! guard"
    "Environment-access guard"
    "Re-export guard"
    "Git file-size guard"
    "CI pinning guard"
    "Skip-message guard"
    "Ignored-test and fuzzer guard"
    "Lean sorry guard"
)
guard_pids=()
uv run --managed-python --no-project --with mypy==2.4.1 mypy --warn-unreachable \
    --cache-dir=target/elf-mypy scripts/elf_facts.py scripts/elf_verify.py scripts/elf_inputs.py >"$guard_dir/0.log" 2>&1 &
guard_pids+=($!)
uv run --managed-python --script scripts/check-crate-size.py >"$guard_dir/1.log" 2>&1 &
guard_pids+=($!)
uv run --managed-python --script scripts/check-wildcard-imports.py >"$guard_dir/2.log" 2>&1 &
guard_pids+=($!)
uv run --managed-python --script scripts/check-path-attributes.py >"$guard_dir/3.log" 2>&1 &
guard_pids+=($!)
uv run --managed-python --script scripts/check-include-macros.py >"$guard_dir/4.log" 2>&1 &
guard_pids+=($!)
uv run --managed-python --script scripts/check-env-reads.py >"$guard_dir/5.log" 2>&1 &
guard_pids+=($!)
uv run --managed-python --script scripts/check-pub-use.py >"$guard_dir/6.log" 2>&1 &
guard_pids+=($!)
uv run --managed-python --script scripts/check-git-size.py >"$guard_dir/7.log" 2>&1 &
guard_pids+=($!)
uv run --managed-python --script scripts/check-ci-pins.py >"$guard_dir/8.log" 2>&1 &
guard_pids+=($!)
uv run --managed-python --script scripts/check-skip-messages.py >"$guard_dir/9.log" 2>&1 &
guard_pids+=($!)
uv run --managed-python --script scripts/check-test-runners.py >"$guard_dir/10.log" 2>&1 &
guard_pids+=($!)
uv run --managed-python --script scripts/check-lean-sorry.py >"$guard_dir/11.log" 2>&1 &
guard_pids+=($!)

guard_failed=0
for i in "${!guard_pids[@]}"; do
    guard_rc=0
    wait "${guard_pids[$i]}" || guard_rc=$?
    start_release_section "${guard_titles[$i]}"
    cat "$guard_dir/$i.log"
    echo
    if [ "$guard_rc" -ne 0 ]; then
        guard_failed=$guard_rc
    fi
done
rm -rf "$guard_dir"
if [ "$guard_failed" -ne 0 ]; then
    exit "$guard_failed"
fi

harness_dir=$(mktemp -d)
(
    cargo test --locked -p bald-bench >"$harness_dir/bench.log" 2>&1 || exit $?
    cargo test --locked -p bald-test-support-fuzz --lib --examples --test runner >"$harness_dir/fuzz_support.log" 2>&1
) &
ws_harness_pid=$!
(
    # The cargo-fuzz package is outside the workspace and uses fuzz/target, so it
    # builds cleanly alongside the workspace harness tests above.
    cargo check --manifest-path fuzz/Cargo.toml --all-targets --locked || exit $?
    cargo test --manifest-path fuzz/Cargo.toml --test codec_contracts --test wasm_input --locked
) >"$harness_dir/fuzz_crate.log" 2>&1 &
fuzz_harness_pid=$!
ws_harness_rc=0
fuzz_harness_rc=0
wait "$ws_harness_pid" || ws_harness_rc=$?
wait "$fuzz_harness_pid" || fuzz_harness_rc=$?
start_release_section "benchmark and routing harness checks"
[ ! -f "$harness_dir/bench.log" ] || cat "$harness_dir/bench.log"
echo

start_release_section "Loom model checks"
# --cfg loom puts the output preparation controller on Loom's atomics and
# locks. A separate target directory keeps the flag from invalidating the
# main build.
CARGO_TARGET_DIR=target/loom RUSTFLAGS="--cfg loom" \
    cargo test --profile ci-test --locked -p bald-output-populate --lib || exit 1
echo

start_release_section "native fuzz harness check"
[ ! -f "$harness_dir/fuzz_crate.log" ] || cat "$harness_dir/fuzz_crate.log"
[ ! -f "$harness_dir/fuzz_support.log" ] || cat "$harness_dir/fuzz_support.log"
echo
rm -rf "$harness_dir"
if [ "$ws_harness_rc" -ne 0 ]; then exit "$ws_harness_rc"; fi
if [ "$fuzz_harness_rc" -ne 0 ]; then exit "$fuzz_harness_rc"; fi

fi
[ "$release_suite" != harnesses ] || exit 0

if [ "$release_suite" != prebuilt ]; then
    start_release_section "production release build"
    # Build the shipping ThinLTO configuration once. Tests use the ci-test profile
    # below so Cargo does not repeat whole-program optimization for every crate's
    # independently linked test harness.
    (
        if [ -n "${BALD_RELEASE_RUSTC_WRAPPER:-}" ]; then
            export RUSTC_WRAPPER="$BALD_RELEASE_RUSTC_WRAPPER"
        fi
        cargo build --release --locked -p bald -p bald-elf -p bald-macho -p bald-pe -p bald-wasm
    ) || exit 1
    echo
fi

start_release_section "required native LTO helper"
# The LTO tests build their helper into the profile directory on demand;
# this copy serves the scripts. Here a missing LLVM fails instead of skipping.
if [ -n "$validation_inputs" ]; then
    install -D "$validation_inputs/libbald-lto.so" target/ci-test/libbald-lto.so || exit 1
else
    cargo run --quiet --locked -p bald-lto-build -- || exit 1
fi
export BALD_REQUIRE_NATIVE_LTO=1
echo

prebuilt_test_args=(
    -p bald-test-support-python --test standalone_formats --test relocations --test pe_coordinates
    -p bald-test-support-drivers --test process_heap_policy --test wasm_lto_companion
)
if [ -z "$validation_inputs" ]; then
    prebuilt_test_args+=(-p bald-test-support-base --test standalone_dependencies)
fi
cargo test --locked --no-run "${prebuilt_test_args[@]}" || exit 1

prebuilt_dir=$(mktemp -d)
deps_pid=
if [ -z "$validation_inputs" ]; then
    cargo test --locked -p bald-test-support-base --test standalone_dependencies -- --ignored >"$prebuilt_dir/deps.log" 2>&1 &
    deps_pid=$!
fi
BALD_TEST_RELEASE_DIR="$PWD/target/release" \
    cargo test --locked -p bald-test-support-python --test standalone_formats -- --ignored >"$prebuilt_dir/formats.log" 2>&1 &
formats_pid=$!
BALD_TEST_RELEASE_DIR="$PWD/target/release" \
    cargo test --locked -p bald-test-support-drivers --test process_heap_policy -- --ignored --nocapture >"$prebuilt_dir/heap.log" 2>&1 &
heap_pid=$!
# Every relocation of the Mach-O and COFF C/C++ corpora, checked in the linked output.
BALD_TEST_LINKER="$PWD/target/release/bald" \
    cargo test --locked -p bald-test-support-python --test relocations -- --ignored >"$prebuilt_dir/relocs.log" 2>&1 &
relocs_pid=$!
BALD_TEST_LINKER="$PWD/target/release/bald" \
    cargo test --locked -p bald-test-support-python --test pe_coordinates -- --ignored >"$prebuilt_dir/pe_coords.log" 2>&1 &
pe_coords_pid=$!
BALD_TEST_WASM_BINARY="$PWD/target/release/bald-wasm" \
    cargo test --locked -p bald-test-support-drivers --test wasm_lto_companion -- --ignored --nocapture >"$prebuilt_dir/wasm.log" 2>&1 &
wasm_pid=$!

deps_rc=0; formats_rc=0; heap_rc=0; relocs_rc=0; pe_coords_rc=0; wasm_rc=0
if [ -n "$deps_pid" ]; then wait "$deps_pid" || deps_rc=$?; fi
wait "$formats_pid" || formats_rc=$?
wait "$heap_pid" || heap_rc=$?
wait "$relocs_pid" || relocs_rc=$?
wait "$pe_coords_pid" || pe_coords_rc=$?
wait "$wasm_pid" || wasm_rc=$?

start_release_section "standalone format binaries"
if [ -n "$deps_pid" ]; then cat "$prebuilt_dir/deps.log"; fi
cat "$prebuilt_dir/formats.log"
cat "$prebuilt_dir/heap.log"
echo

start_release_section "Mach-O and PE relocation verifiers"
cat "$prebuilt_dir/relocs.log"
cat "$prebuilt_dir/pe_coords.log"
echo

start_release_section "Wasm semantic regressions"
cat "$prebuilt_dir/wasm.log"
echo
rm -rf "$prebuilt_dir"

if [ "$deps_rc" -ne 0 ]; then exit "$deps_rc"; fi
if [ "$formats_rc" -ne 0 ]; then exit "$formats_rc"; fi
if [ "$heap_rc" -ne 0 ]; then exit "$heap_rc"; fi
if [ "$relocs_rc" -ne 0 ]; then exit "$relocs_rc"; fi
if [ "$pe_coords_rc" -ne 0 ]; then exit "$pe_coords_rc"; fi
if [ "$wasm_rc" -ne 0 ]; then exit "$wasm_rc"; fi

# These are Linux-capable checks for failures first found on macOS. The gate
# deliberately uses a symlinked temporary directory and rejects skip-passes.
[ "$MODE" = "--release-checks" ] || linux_portability_tests || exit 1

[ "$MODE" != "--release-checks" ] || exit 0
workspace_tests || exit $?
fi

if [ "$MODE" = "--full" ] || [ "$MODE" = "--deep-tests" ]; then
    diff_dir=$(mktemp -d)
    diff_titles=(
        "differential sweep (7 semantic + 50 randomized vs GNU ld)"
        "differential sweep (AArch64/RISC-V, 8 semantic each vs GNU ld)"
        "differential sweep (PE, 8 semantic + 30 randomized vs lld-link)"
        "differential sweep (Mach-O, 30 iterations vs ld64.lld)"
        "differential sweep (Mach-O ICF, 30 iterations, run with/without folding)"
    )
    diff_pids=()
    uv run --managed-python --script scripts/difftest.py 50 >"$diff_dir/0.log" 2>&1 &
    diff_pids+=($!)
    uv run --managed-python --script scripts/difftest-cross.py >"$diff_dir/1.log" 2>&1 &
    diff_pids+=($!)
    uv run --managed-python --script scripts/difftest-pe.py 30 >"$diff_dir/2.log" 2>&1 &
    diff_pids+=($!)
    uv run --managed-python --script scripts/difftest-macho.py 30 >"$diff_dir/3.log" 2>&1 &
    diff_pids+=($!)
    uv run --managed-python --script scripts/difftest-macho-icf.py 30 >"$diff_dir/4.log" 2>&1 &
    diff_pids+=($!)
    diff_failed=0
    for i in "${!diff_pids[@]}"; do
        diff_rc=0
        wait "${diff_pids[$i]}" || diff_rc=$?
        echo
        echo "== ${diff_titles[$i]} =="
        cat "$diff_dir/$i.log"
        stage_passed "${diff_titles[$i]}" "$diff_dir/$i.log" "$diff_rc" || diff_failed=1
    done
    rm -rf "$diff_dir"
    if [ "$diff_failed" -ne 0 ]; then
        exit "$diff_failed"
    fi
    echo
    run_stage "runtime differential sweep (5 program families, 5 seeds per target under qemu, vs GNU ld and LLD)" \
        uv run --managed-python --script scripts/difftest-elf-runtime.py --seeds 5 || exit 1
    # Relaxation bugs need a rare layout: 5 seeds would find next to none.
    run_stage "RISC-V relaxation limits (RV64 and RV32, 200 self-checking programs each)" \
        uv run --managed-python --script scripts/difftest-elf-runtime.py --target riscv64,riscv32 --family relax \
        --seeds 200 || exit 1
    run_stage "differential scale corpus (262k globals vs GNU ld)" \
        uv run --managed-python --script scripts/difftest-scale.py || exit 1
    # Short per-fuzzer budgets catch regressions; FUZZ_SECS sets soak duration.
    echo "== fuzz sweep (${FUZZ_SECS}s per fuzzer, ${FUZZ_SEED:+FUZZ_SEED=}${FUZZ_SEED:-default seeds}) =="
    source scripts/fuzz-runners.sh
    build_fuzz_runners || exit 1
    # Summaries print in this order once every fuzzer has finished.
    fuzz_report() {
        local label=$1 log=$2 status=$3 command=$4
        printf '  %-24s %s\n' "$label" "$(tail -1 "$log")"
        case $label in
            fuzz-symbolized-*|fuzz-script-exact|fuzz-incremental-lua)
                grep -E "^(skipping|[0-9]+ \[)" "$log" | head -3 | cut -c1-200 | sed 's/^/      /' ;;
            fuzz-pe-relink-behavior*)
                grep -E "^(skipping|FINDING)" "$log" | head -3 | sed 's/^/      /' ;;
            *)
                grep -E "^(skipping|\[)" "$log" | head -3 | sed 's/^/      /' ;;
        esac
        stage_passed "$label" "$log" "$status" && return
        # The cases it kept are lost with a CI runner.
        echo "      status $status: $command"
        tail -n 40 "$log" | cut -c1-400 | sed 's/^/      /'
        return 1
    }
    for f in fuzz fuzz-semantic fuzz-relocatable fuzz-archive \
             fuzz-dso fuzz-text fuzz-text-semantic fuzz-symbol-options \
             fuzz-gc-semantic fuzz-icf-semantic fuzz-comdat-semantic \
             fuzz-resolution-semantic fuzz-resolution-wasm fuzz-options-wasm fuzz-dynamic-semantic \
             fuzz-lto-resolution fuzz-incremental fuzz-incremental-dynamic fuzz-tls-semantic \
             fuzz-script-sections fuzz-script-replace fuzz-script-lma \
             fuzz-emit-relocs fuzz-unwind-semantic \
             fuzz-init-order fuzz-version-binding fuzz-as-needed-semantic \
             fuzz-response fuzz-macho \
             fuzz-macho-semantic fuzz-coff fuzz-pdb-type-server fuzz-manifest fuzz-pe-cache \
             fuzz-gc-semantic-pe fuzz-icf-semantic-pe \
             fuzz-init-order-pe fuzz-tls-semantic-pe fuzz-unwind-semantic-pe \
             fuzz-archive-members-pe fuzz-pdb-semantic-pe fuzz-weak-resolution-pe \
             fuzz-export-relink-pe; do
        fuzz_command "$f"
        fuzz_start "$f" "${runner[@]}" "$FUZZ_SECS" "${fuzz_seed[@]}"
    done
    # Exact script layouts gate on crashes and hangs only.
    for f in fuzz-symbolized-elf fuzz-symbolized-pe fuzz-symbolized-macho \
             fuzz-script-exact fuzz-incremental-lua; do
        fuzz_command "$f"
        fuzz_start "$f" "${runner[@]}" "$FUZZ_SECS" "${fuzz_seed[@]}"
    done
    for arch in aarch64 riscv64; do
        fuzz_command fuzz-symbolized-elf
        fuzz_start "fuzz-symbolized-elf ($arch)" "${runner[@]}" "$FUZZ_SECS" "${fuzz_seed[@]}" --arch "$arch"
    done
    # PE /incremental patches against scratch links, compared by emulated
    # behaviour: a few seeds per architecture with a patch path.
    for arch in x64 arm64; do
        fuzz_command fuzz-pe-relink-behavior
        fuzz_start "fuzz-pe-relink-behavior ($arch)" "${runner[@]}" \
            --bald "$PWD/target/release/bald" --arch "$arch" --seeds 1000 --steps 15 --seconds "$FUZZ_SECS" \
            ${FUZZ_SEED:+--seed "$FUZZ_SEED"}
    done
    fuzz_command fuzz-shared-library-relinks
    fuzz_start fuzz-shared-library-relinks "${runner[@]}" --bald "$PWD/target/release/bald" --jobs 1 \
        --sessions "$((FUZZ_SECS * 2))" --seed "${FUZZ_SEED:-$RANDOM}"
    fuzz_fail=0
    fuzz_finish || fuzz_fail=1
    [ "$fuzz_fail" = 0 ] || { echo "FUZZ SWEEP FAILED"; exit 1; }
    tail_dir=$(mktemp -d)
    uv run --managed-python --script scripts/soak-incremental.py >"$tail_dir/soak.log" 2>&1 &
    soak_pid=$!
    ./scripts/corpus-check.sh >"$tail_dir/corpus.log" 2>&1 &
    corpus_pid=$!
    soak_rc=0
    corpus_rc=0
    wait "$soak_pid" || soak_rc=$?
    echo
    echo "== incremental soak =="
    cat "$tail_dir/soak.log"
    wait "$corpus_pid" || corpus_rc=$?
    echo
    echo "== execute-what-you-link corpus =="
    cat "$tail_dir/corpus.log"
    tail_failed=0
    stage_passed "incremental soak" "$tail_dir/soak.log" "$soak_rc" || tail_failed=1
    stage_passed "execute-what-you-link corpus" "$tail_dir/corpus.log" "$corpus_rc" || tail_failed=1
    rm -rf "$tail_dir"
    [ "$tail_failed" = 0 ] || exit 1
    echo
    run_stage "self-host" ./scripts/selfhost.sh || exit 1
fi

echo
if [ "${#stages_not_run[@]}" -ne 0 ]; then
    echo "${#stages_not_run[@]} STAGES CHECKED NOTHING on this host:"
    printf '  %s\n' "${stages_not_run[@]}"
    echo "Every other stage passed (their skips are listed above)"
else
    echo "ALL GREEN (skips above are visible, not hidden)"
fi
