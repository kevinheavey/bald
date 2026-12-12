#!/bin/bash
# Same-run instruction-count regression gate.
#
# Usage:
#   cp target/release/bald /tmp/bald-control
#   # edit, then rebuild the candidate with scripts/build-release.sh
#   scripts/perf-gate.sh /tmp/bald-control
#   scripts/perf-gate.sh --synthetic-only /tmp/bald-control  # no corpus needed
#
# Besides the corpus rows, two synthetic rows are generated in the temporary
# directory: `tiny` links 2000 one-function objects with the default layout
# choice (which probes every input), so a per-input cost added to the driver
# shows up; `tinywarm` primes an explicit `--cache` path and
# then measures an incremental relink after one input changes. Their counts are
# small and repeat closely, so they use a tighter tolerance (TINY_TOL_BP).
#
# BALD_THREADS=1: callgrind counts the instructions of rayon's idle
# spinning, which depends on scheduling and load.
#
# Large mmap outputs go to /dev/shm when it has room: Valgrind has SIGBUSed
# on instrumented shared mappings backed by /tmp's filesystem.
#
# Absolute Ir baselines do not transfer between machines; always compare
# against a same-run control.
set -euo pipefail
cd "$(dirname "$0")/.."

usage() {
    cat <<'EOF'
usage: scripts/perf-gate.sh [--synthetic-only] CONTROL_BINARY
EOF
}

SYNTHETIC_ONLY=0
case ${1:-} in
    -h|--help) usage; exit 0 ;;
    --synthetic-only) SYNTHETIC_ONLY=1; shift ;;
esac
if [ "$#" -ne 1 ]; then
    echo "perf-gate: exactly one control binary is required" >&2
    usage >&2
    exit 2
fi

# BALD_GATE_CANDIDATE gates a binary built elsewhere (pgo-select builds and
# gates its candidates concurrently); the default is the tree's release binary.
BALD=${BALD_GATE_CANDIDATE:-$PWD/target/release/bald}
CONTROL=$1
BENCH=${BALD_BENCH_ROOT:-/home/user/reference/bench}
W6_DIR=${BALD_W6_DIR:-$BENCH/llvm-driver}
W10_RSP=${BALD_W10_RSP:-$BENCH/rgd/link.rsp}
# Fair scheduling prevents the caller and its single Rayon worker from
# charging unbounded idle-search instructions while the other thread is ready.
TOL_BP=150 # basis points: fail only above +1.50%
TINY_TOL_BP=5 # synthetic rows: fail above +0.05%; A/A noise is under 0.01%
TINY_INPUTS=2000

if ! command -v valgrind >/dev/null; then
    echo "perf-gate: valgrind is required" >&2
    exit 1
fi
if ! command -v clang >/dev/null; then
    echo "perf-gate: clang is required to generate the synthetic inputs" >&2
    exit 1
fi
# The PE and Wasm rows run their outputs; the Mach-O row counts its exports.
[ "$SYNTHETIC_ONLY" = 1 ] || for tool in wine node llvm-nm; do
    if ! command -v "$tool" >/dev/null; then
        echo "perf-gate: $tool is required for the corpus rows" >&2
        exit 1
    fi
done
if [ "$SYNTHETIC_ONLY" = 1 ]; then
    :
elif [ ! -d "$BENCH/w1" ]; then
    echo "perf-gate: required benchmark corpus is missing: $BENCH/w1" >&2
    exit 1
fi
if [ "$SYNTHETIC_ONLY" = 0 ] && [ ! -d "$W6_DIR" ]; then
    echo "perf-gate: required benchmark corpus is missing: $W6_DIR" >&2
    exit 1
fi
[ "$SYNTHETIC_ONLY" = 1 ] || for f in "$BENCH/llvm-link.rsp" "$BENCH/llvm-gc-link.rsp" \
         "$W10_RSP" "$BENCH/musl/main.o" \
         "$BENCH"/cpp-{pe,mingw,macho,wasm}/link.rsp \
         /usr/lib/x86_64-linux-musl/crt1.o \
         /usr/lib/x86_64-linux-musl/libc.a; do
    if [ ! -f "$f" ]; then
        echo "perf-gate: required corpus input is missing: $f" >&2
        exit 1
    fi
done
if [ ! -x "$BALD" ]; then
    echo "perf-gate: candidate $BALD is not executable (run scripts/build-release.sh first)" >&2
    exit 1
fi
if [ ! -x "$CONTROL" ]; then
    echo "perf-gate: control $CONTROL is not executable" >&2
    exit 1
fi
BALD=$(realpath "$BALD")
CONTROL=$(realpath "$CONTROL")
if [ "$BALD" -ef "$CONTROL" ]; then
    echo "perf-gate: control and candidate resolve to the same file: $BALD" >&2
    echo "perf-gate: snapshot the control before rebuilding the candidate." >&2
    exit 1
fi

# A different build (cargo test --release, a debug-info change) silently
# replaces the default binary and moves every count. The candidate stamp is
# written by build-release.sh. A snapshotted control intentionally needs no
# adjacent stamp.
if [ "$BALD" = "$PWD/target/release/bald" ]; then
    if [ ! -f "$BALD.release-stamp" ] || [ "$BALD" -nt "$BALD.release-stamp" ]; then
        echo "perf-gate: $BALD is newer than its build stamp — another build has" >&2
        echo "perf-gate: replaced the gate's binary. Run scripts/build-release.sh and retry." >&2
        exit 1
    fi
fi

BALD_SOURCE=$BALD
CONTROL_SOURCE=$CONTROL

GATE_TMPROOT=${TMPDIR:-/tmp}
# The full thirteen-row run retains its callgrind files until the comparison,
# so require 1 GiB rather than blindly choosing a nearly-full tmpfs.
shm_avail=$(df -Pk /dev/shm 2>/dev/null | awk 'NR == 2 { print $4 }')
if [ -d /dev/shm ] && [ -w /dev/shm ] \
    && [[ ${shm_avail:-0} =~ ^[0-9]+$ ]] && [ "$shm_avail" -ge 1048576 ]; then
    GATE_TMPROOT=/dev/shm
fi
T=$(mktemp -d "$GATE_TMPROOT/bald-perf-gate.XXXXXX")
trap 'rm -rf "$T"' EXIT
mkdir -p "$T/base" "$T/cand"

# Bald reads /proc/self/cmdline directly, so argv[0] is part of the measured
# input. Running the workspace candidate through its long absolute path while
# the saved control usually lives under /tmp systematically charges the
# candidate extra copy and UTF-8-validation instructions. Stage both binaries
# under equal-length paths; the copies happen outside every measured process.
install -m 755 "$CONTROL_SOURCE" "$T/base/bald"
install -m 755 "$BALD_SOURCE" "$T/cand/bald"
CONTROL="$T/base/bald"
BALD="$T/cand/bald"

# W5 is conventionally supplied as a response file. Its stable, sorted input
# list is generated once and shared by both arms.
if [ "$SYNTHETIC_ONLY" = 0 ]; then
    (cd "$BENCH" && find cpp-dbg -maxdepth 1 -name '*.o' -printf '%p\n' | LC_ALL=C sort > "$T/w5.rsp")
    mapfile -t W1_ARGS < <(cd "$BENCH/w1" && printf '%s\n' s*.o)
    W1_ARGS+=(main.o)
fi

# Synthetic inputs, generated once and shared by both arms: a freestanding
# _start that exits with f0()'s value, and TINY_INPUTS one-function objects.
# f0-next.o is the edit `tinywarm` relinks after: same exit value, new code.
# Sources stay under $T/tiny-src; the EXIT trap removes them.
TINY=$T/tiny
mkdir -p "$TINY" "$T/tiny-src"
printf 'int f0(void);\nvoid _start(void){int r=f0();__asm__ volatile("syscall"::"a"(60),"D"(r));for(;;);}\n' \
    > "$T/tiny-src/start.c"
for ((i = 0; i < TINY_INPUTS; i++)); do
    printf 'int f%d(void){return %d;}\n' "$i" $((i == 0 ? 23 : i)) > "$T/tiny-src/f$i.c"
done
printf 'static volatile int k=22;\nint f0(void){return k+1;}\n' > "$T/tiny-src/f0-next.c"
(cd "$T/tiny-src" && printf '%s\n' *.c | xargs -P "$(nproc)" -n 50 \
    clang -target x86_64-linux-gnu -O1 -fno-pic -c) >/dev/null
mv "$T"/tiny-src/*.o "$TINY"
(cd "$TINY" && { echo start.o; for ((i = 0; i < TINY_INPUTS; i++)); do echo "f$i.o"; done; }) > "$TINY/link.rsp"

controlled() {
    local name
    while IFS= read -r name; do
        case "$name" in
            BALD_*|WILD_*|RELD_*|RAYON_*|OMP_*|GOMP_*|MALLOC_*|MIMALLOC_*|JEMALLOC_*|KMP_*|MOLD_*|DYLD_*|Malloc*)
                unset "$name"
                ;;
        esac
    done < <(env | sed 's/=.*//' | LC_ALL=C sort)
    unset CARGO_MAKEFLAGS GLIBC_TUNABLES LD_BIND_NOW LD_LIBRARY_PATH LD_PRELOAD \
        MAKEFLAGS MFLAGS NUM_JOBS RUST_BACKTRACE RUST_LIB_BACKTRACE RUST_MIN_STACK
    # No relink slack unless a command asks: controls built before the
    # incremental layout became the default leave none.
    export BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL=0 LANG=C LC_ALL=C TZ=UTC
    "$@"
}

verify_output() { # workload output
    local name=$1 out=$2 want rc
    [ -s "$out" ] || {
        echo "perf-gate: $name produced no non-empty output" >&2
        return 1
    }
    case $name in
        w6|w8|w10|w6null)
            controlled "$out" --version >/dev/null 2>&1
            return
            ;;
        macho)
            # It cannot run here: every routine must be exported.
            want=$(controlled llvm-nm -gU "$out" 2>/dev/null | grep -c exported_computation_routine) || true
            if [ "$want" != 3600 ]; then
                echo "perf-gate: $name exports $want routines, expected 3600" >&2
                return 1
            fi
            return
            ;;
        w1) want=17 ;;
        w5) want=26 ;;
        musl) want=42 ;;
        tiny|tinywarm) want=23 ;;
        pe|mingw|wasm) want=25 ;;
        *) echo "perf-gate: no output oracle for $name" >&2; return 1 ;;
    esac
    local run=("$out")
    case $name in
        pe|mingw) cp "$out" "$out.exe" && run=(env WINEDEBUG=-all wine "$out.exe") ;;
        wasm)
            run=(node -e 'const fs = require("fs");
const module = new WebAssembly.Module(fs.readFileSync(process.argv[1]));
process.exit(new WebAssembly.Instance(module, {}).exports.run());' "$out")
            ;;
    esac
    if controlled "${run[@]}" >/dev/null 2>&1; then rc=0; else rc=$?; fi
    if [ "$rc" -ne "$want" ]; then
        echo "perf-gate: $name output returned $rc, expected $want" >&2
        return 1
    fi
}

summary() {
    local file=$1 count
    count=$(awk '/^summary:/ {print $2}' "$file")
    if ! [[ $count =~ ^[0-9]+$ ]]; then
        echo "perf-gate: no callgrind summary in $file" >&2
        return 1
    fi
    printf '%s\n' "$count"
}

measure() { # side binary name workdir [-flavor NAME] args...
    local side=$1 bin=$2 name=$3 wd=$4
    shift 4
    local out="$T/$side/out" cg="$T/$side/$name.cg" err="$T/$side/$name.stderr"
    rm -rf "$out" "$out.exe" "$out.pdb" "$out.bald-cache" "$(dirname "$out")/.$(basename "$out").bald-cache.d" "$cg" "$err"
    # -flavor comes first; lld-link's flavor names its output with /out:.
    local flavor=() output=(-o "$out")
    if [ "${1:-}" = -flavor ]; then
        flavor=("$1" "$2")
        shift 2
        [ "${flavor[1]}" = link ] && output=("/out:$out")
    fi
    # DEFAULT_LAYOUT=1 leaves the layout to the link's default choice, which
    # probes the inputs for debug information.
    if ! (cd "$wd" && controlled env ${DEFAULT_LAYOUT:+-u BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL} \
        BALD_THREADS=1 BALD_CACHE=0 valgrind --tool=callgrind --fair-sched=yes --callgrind-out-file="$cg" \
        "$bin" "${flavor[@]}" --no-fork "$@" "${output[@]}" >/dev/null 2>"$err"); then
        echo "perf-gate: $side $name link FAILED" >&2
        tail -20 "$err" >&2
        return 1
    fi
    verify_output "$name" "$out" || return 1
    summary "$cg"
}

measure_null() { # side binary
    local side=$1 bin=$2
    local out="$T/$side/null" cg="$T/$side/w6null.cg"
    local prime_err="$T/$side/w6null-prime.stderr" err="$T/$side/w6null.stderr"
    rm -rf "$out" "$out.bald-cache" "$(dirname "$out")/.$(basename "$out").bald-cache.d" "$cg" "$prime_err" "$err"
    # Prime under the same instrumented invocation. Native and Valgrind
    # invocations can have different argument identities; priming natively
    # silently measured a full fallback rather than the intended null path.
    for log in "$prime_err" "$err"; do
        if ! (cd "$W6_DIR" && controlled env BALD_THREADS=1 \
            valgrind --tool=callgrind --fair-sched=yes --callgrind-out-file="$cg" \
            "$bin" --no-fork --stats "@$BENCH/llvm-link.rsp" -o "$out" \
            >/dev/null 2>"$log"); then
            echo "perf-gate: $side w6null invocation FAILED" >&2
            tail -20 "$log" >&2
            return 1
        fi
        verify_output w6null "$out" || return 1
    done
    # The measured invocation itself supplies the route oracle. Both arms
    # include the same single timing line; no separate run can certify it.
    if ! grep -q '^bald: null-link:' "$err"; then
        echo "perf-gate: $side w6null measurement did not take the null-link path" >&2
        tail -20 "$err" >&2
        return 1
    fi
    summary "$cg"
}

measure_warm() { # side binary
    local side=$1 bin=$2 wd cg log
    # A fresh copy each time: the measured link must start from the primed
    # cache of an unedited f0.o, whichever arm ran before.
    wd=$(mktemp -d "$T/$side/tinywarm.XXXXXX")
    cg="$wd/tinywarm.cg"
    cp -a "$TINY"/. "$wd"
    # Prime under the same instrumented invocation, as measure_null does, then
    # edit one input so the measured link reuses the cache for the rest.
    for log in "$wd/prime.stderr" "$wd/measure.stderr"; do
        if ! (cd "$wd" && controlled env BALD_THREADS=1 \
            valgrind --tool=callgrind --fair-sched=yes --callgrind-out-file="$cg" \
            "$bin" --no-fork --incremental --cache="$wd/link.cache" @link.rsp -o "$wd/out" \
            >/dev/null 2>"$log"); then
            echo "perf-gate: $side tinywarm invocation FAILED" >&2
            tail -20 "$log" >&2
            return 1
        fi
        verify_output tinywarm "$wd/out" || return 1
        cp "$wd/f0-next.o" "$wd/f0.o"
    done
    if [ ! -s "$wd/link.cache" ]; then
        echo "perf-gate: $side tinywarm left no cache at the explicit --cache path" >&2
        return 1
    fi
    summary "$cg"
}

# BALD_GATE_CONTROL_CACHE lets a caller that gates several candidates
# against one control in one sitting (pgo-select) measure the control once.
# Counts for an unchanged binary and corpus repeat to within 0.01% (A/A), and
# entries are keyed by the control's hash. The caller owns the directory and
# must not keep it past a corpus change.
CONTROL_CACHE=${BALD_GATE_CONTROL_CACHE:-}
CONTROL_KEY=$(sha256sum "$CONTROL" | awk '{print $1}')
# The null workload now certifies the measured route under Valgrind.
CONTROL_KEY="$CONTROL_KEY-route2-tiny$TINY_INPUTS"
control_count() { # name command...
    local name=$1 cached
    shift
    cached="$CONTROL_CACHE/$CONTROL_KEY.$name"
    if [ -n "$CONTROL_CACHE" ] && [ -s "$cached" ]; then
        cat "$cached"
        return
    fi
    local count
    count=$("$@") || return 1
    if [ -n "$CONTROL_CACHE" ]; then
        # Atomic: concurrent gates may race to fill the same entry.
        mkdir -p "$CONTROL_CACHE"
        printf '%s\n' "$count" >"$cached.$$" && mv "$cached.$$" "$cached"
    fi
    printf '%s\n' "$count"
}

declare -A BASE CUR
run_pair() { # name workdir args...
    local name=$1 wd=$2
    shift 2
    BASE[$name]=$(control_count "$name" measure base "$CONTROL" "$name" "$wd" "$@")
    CUR[$name]=$(measure cand "$BALD" "$name" "$wd" "$@")
}

ROWS=()
if [ "$SYNTHETIC_ONLY" = 0 ]; then
    run_pair w1 "$BENCH/w1" "${W1_ARGS[@]}"
    run_pair w5 "$BENCH" "@$T/w5.rsp"
    run_pair w6 "$W6_DIR" "@$BENCH/llvm-link.rsp"
    run_pair w8 "$W6_DIR" "@$BENCH/llvm-gc-link.rsp"
    run_pair w10 "$BENCH" "@$W10_RSP"
    run_pair musl "$BENCH" /usr/lib/x86_64-linux-musl/crt1.o \
        "$BENCH/musl/main.o" /usr/lib/x86_64-linux-musl/libc.a
    # The W5 program in the other formats, with each one's debug information.
    run_pair pe "$BENCH/cpp-pe" -flavor link /entry:entry /subsystem:console /nodefaultlib \
        /debug /incremental:no @link.rsp
    run_pair mingw "$BENCH/cpp-mingw" @link.rsp
    run_pair macho "$BENCH/cpp-macho" -arch arm64 -platform_version macos 11 11 -dylib \
        -install_name @rpath/libbench.dylib @link.rsp
    run_pair wasm "$BENCH/cpp-wasm" --no-entry @link.rsp
    BASE[w6null]=$(control_count w6null measure_null base "$CONTROL")
    CUR[w6null]=$(measure_null cand "$BALD")
    ROWS+=(w1 w5 w6 w8 w10 musl pe mingw macho wasm w6null)
fi
DEFAULT_LAYOUT=1 run_pair tiny "$TINY" @link.rsp
BASE[tinywarm]=$(control_count tinywarm measure_warm base "$CONTROL")
CUR[tinywarm]=$(measure_warm cand "$BALD")
ROWS+=(tiny tinywarm)

echo "perf-gate: same-run A/B, BALD_THREADS=1, tolerance +1.50% (synthetic rows +0.05%)"
echo "perf-gate: control   $(sha256sum "$CONTROL" | awk '{print $1}')  $CONTROL"
echo "perf-gate: candidate $(sha256sum "$BALD" | awk '{print $1}')  $BALD"

fail=0
printf "%-8s %14s %14s %9s\n" load control candidate delta
for name in "${ROWS[@]}"; do
    tol=$TOL_BP
    case $name in tiny|tinywarm) tol=$TINY_TOL_BP ;; esac
    tol_text="$((tol / 100)).$(printf '%02d' $((tol % 100)))%"
    base=${BASE[$name]}
    cur=${CUR[$name]}
    # Hundredths of a percent for display; exact cross-multiplication for the
    # verdict avoids integer truncation around the 1.50% boundary.
    raw_delta=$((cur - base))
    d=$(( raw_delta * 10000 / base ))
    sign=+; [ "$raw_delta" -lt 0 ] && sign=-
    a=$d; [ "$a" -lt 0 ] && a=$((-a))
    printf "%-8s %14s %14s %6s%d.%02d%%\n" \
        "$name" "$base" "$cur" "$sign" $((a / 100)) $((a % 100))
    if [ $((cur * 10000)) -gt $((base * (10000 + tol))) ]; then
        echo "  ^ REGRESSION on $name: candidate exceeds control by more than $tol_text"
        fail=1
    elif [ $((cur * 10000)) -lt $((base * (10000 - tol))) ]; then
        echo "  ^ improvement on $name beyond $tol_text"
    fi
done

[ "$fail" = 0 ] && echo "perf-gate: OK" || echo "perf-gate: FAILED"
exit "$fail"
