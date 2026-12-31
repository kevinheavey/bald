#!/usr/bin/env bash
# Run repository checks, then release checks by default, then optional tests.
#
#   scripts/check-before-commit.sh
#   scripts/check-before-commit.sh --test elf_options_output -p bald-args
#   scripts/check-before-commit.sh --parallel-release
#   scripts/check-before-commit.sh --lean-only
#   scripts/check-before-commit.sh --quick
#
# --parallel-release starts Clippy and proof probes alongside repository
# checks. Even if a guard fails, the script waits for the build to finish.
# --lean-only requires staged Lean sources under verification/ exclusively.
# --quick is for publishers integrating checked branches. Both modes skip
# release Clippy, proof probes and compiling mutants. See Rollup verification in
# scripts/README.md. Repeat --test NAME for bald integration tests and
# -p CRATE for crate tests, both using the ci-test profile.
set -uo pipefail
cd "$(git rev-parse --show-toplevel)"

tests=()
packages=()
quick=false
lean_only=false
parallel_release=false
while (($#)); do
    case "$1" in
    --test) tests+=("$2"); shift 2 ;;
    -p) packages+=(-p "$2"); shift 2 ;;
    --lean-only) quick=true; lean_only=true; shift ;;
    --quick) quick=true; shift ;;
    --parallel-release) parallel_release=true; shift ;;
    -h | --help) sed -n '2,/^set /{ /^#/p; }' "$0" | sed 's/^# \{0,1\}//'; exit 0 ;;
    *) echo "check-before-commit: unknown argument $1 (see --help)" >&2; exit 2 ;;
    esac
done

fail() {
    echo "check-before-commit: FAILED: $*" >&2
    exit 1
}

if $parallel_release && $quick; then
    fail "--parallel-release requires a full run and cannot be combined with --quick or --lean-only"
fi

if $lean_only; then
    # Treat renames as deletion plus addition so both paths must qualify.
    git diff --cached --quiet --no-renames HEAD -- . ':(exclude,glob)verification/**/*.lean' ||
        fail "--lean-only requires every staged path to be a Lean source under verification/"
    git diff --cached --quiet HEAD -- .
    [[ $? == 1 ]] || fail "--lean-only requires staged changes"
fi

guard() {
    echo "check-before-commit: $1"
    python3 "scripts/$1.py" || fail "$1"
}

# Keep successful unittest output quiet, but show the actual failure.
unit_test() {
    local output
    if ! output=$(python3 "scripts/$1.py" 2>&1); then
        echo "$output" >&2
        fail "$1"
    fi
}

catalogs() {
    # An edit to a line that a mutation of the Lean catalogs replaces fails this.
    echo "check-before-commit: check-crates-aeneas --check"
    python3 scripts/check-crates-aeneas.py --check || fail "the catalogs of scripts/check-crates-aeneas.py"
}

proof_plan() {
    # Moving a function that a roadmap links to fails this.
    echo "check-before-commit: check-proof-plan"
    if ! plan=$(scripts/check-proof-plan.sh 2>&1); then
        grep -E ' line [0-9]+ |^[\w.-]+\.md:|Error|^FAIL|FAILED' <<<"$plan" >&2 || echo "$plan" >&2
        fail "check-proof-plan"
    fi
}

proofs() {
    # The Lean linkers for the formats may import only their own modules and the shared ones.
    echo "check-before-commit: check-lean-formats --imports"
    python3 scripts/check-lean-formats.py --imports || fail "the imports of the Lean linkers"

    # Only a note: whether the generated programs changed takes a build and the Aeneas fork to see.
    for branch in proofs main; do
        if base=$(git merge-base HEAD "origin/$branch" 2>/dev/null); then
            echo "check-before-commit: changed-proofs --copied (since origin/$branch)"
            python3 scripts/changed-proofs.py --copied "$base" || fail "changed-proofs"
            break
        fi
    done
}

# Start the long checks first. The tests edit only temporary trees.
worker() {
    local check
    for check in test_changed_proofs test_unshown check-lockfiles test_crates_aeneas test_proof_suites \
        check-proof-plan check-path-attributes check-include-macros catalogs check-proof-modules proofs check-publish-deps \
        check-skip-messages check-pub-use check-test-runners check-lean-sorry check-wildcard-imports check-git-size \
        check-env-reads check-rayon-in-once check-crate-size; do
        # mkdir is atomic even on systems with Bash 3 (no wait -n).
        [[ -d $jobs/$check ]] && continue
        if ! mkdir "$jobs/$check" 2>/dev/null; then
            [[ -d $jobs/$check ]] && continue
            fail "cannot claim $check"
        fi
        case "$check" in
        test_*) unit_test "$check" ;;
        check-proof-plan) proof_plan ;;
        catalogs | proofs) "$check" ;;
        *) guard "$check" ;;
        esac
    done
}

jobs=$(mktemp -d) || fail "check directory"
format_log=$jobs/format
# Drain outstanding jobs even if a signal interrupts a wait.
trap 'wait; rm -rf "$jobs"' EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM

if $parallel_release; then
    scripts/check-release.sh &
    release=$!
fi
python3 scripts/check-format.py >"$format_log" 2>&1 &
format=$!
# Leave room for rustfmt and the subprocesses of the proof plan.
cpus=$(nproc 2>/dev/null || echo 4)
workers=4
if ((cpus >= 8)); then workers=8; fi
pids=()
for ((i=0; i<workers; i++)); do
    worker &
    pids+=($!)
done

failed=false
for pid in "${pids[@]}"; do
    wait "$pid" || failed=true
done
echo "check-before-commit: check-format"
if ! wait "$format"; then
    cat "$format_log" >&2
    fail "check-format"
fi
if $failed; then
    exit 1
fi

if ! $quick; then
    # Mutants build in target/mutants, independently of release artifacts.
    # Wait for both checks even on failure before starting optional tests.
    if ! $parallel_release; then
        scripts/check-release.sh &
        release=$!
    fi
    if git rev-parse --quiet --verify origin/main >/dev/null; then
        echo "check-before-commit: check-mutants"
        (
            unit_test test_check_mutants
            python3 scripts/check-mutants.py || fail "check-mutants"
        ) || failed=true
    fi
    wait "$release" || fail "release checks"
    if $failed; then exit 1; fi
fi

for test in ${tests[@]+"${tests[@]}"}; do
    echo "check-before-commit: cargo test --profile ci-test -p bald --test $test"
    cargo test --profile ci-test -p bald --test "$test" || fail "test target $test"
done
if ((${#packages[@]})); then
    echo "check-before-commit: cargo test --profile ci-test ${packages[*]}"
    cargo test --profile ci-test "${packages[@]}" || fail "crate tests"
fi
echo "check-before-commit: all checks passed"
exit 0
