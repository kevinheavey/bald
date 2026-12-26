#!/usr/bin/env bash
# Run the checks AGENTS.md requires before every commit, and optionally some
# tests, stopping at the first failure:
#
#   scripts/check-before-commit.sh                         # the checks, clippy and the types of the proof tests
#   scripts/check-before-commit.sh --test elf_options_output -p bald-args
#   scripts/check-before-commit.sh --quick                 # the checks alone
#
# --test NAME runs `cargo test --profile ci-test -p bald --test NAME` (an
# end-to-end target under crates/bald/tests/); -p CRATE runs that crate's
# tests. Both repeat. Clippy fails on any warning, as AGENTS.md requires.
#
# Run it again after rebasing onto a newer main: two changes that each pass
# can together put a crate over its size limit. --quick leaves out clippy
# and the Kani proofs, for a rebase over changes that do not touch what the full
# run covered.
set -uo pipefail
cd "$(git rev-parse --show-toplevel)"

tests=()
packages=()
quick=false
while (($#)); do
    case "$1" in
    --test) tests+=("$2"); shift 2 ;;
    -p) packages+=(-p "$2"); shift 2 ;;
    --quick) quick=true; shift ;;
    -h | --help) sed -n '2,16p' "$0" | sed 's/^# \{0,1\}//'; exit 0 ;;
    *) echo "check-before-commit: unknown argument $1 (see --help)" >&2; exit 2 ;;
    esac
done

format=
fail() {
    [[ -z "$format" ]] || kill "$format" 2>/dev/null
    echo "check-before-commit: FAILED: $*" >&2
    exit 1
}

# Formatting takes about as long as the other checks together: run it beside them.
format_log=$(mktemp)
trap 'rm -f "$format_log"' EXIT
python3 scripts/check-format.py >"$format_log" 2>&1 &
format=$!

for check in check-crate-size check-wildcard-imports check-path-attributes check-include-macros \
    check-env-reads check-pub-use check-rayon-in-once check-publish-deps check-git-size \
    check-lockfiles check-skip-messages check-test-runners check-lean-sorry; do
    echo "check-before-commit: $check"
    python3 "scripts/$check.py" || fail "$check"
done

# Moving a function that a roadmap links to fails this.
echo "check-before-commit: check-kani-plan"
if ! plan=$(scripts/check-kani-plan.sh 2>&1); then
    grep -E ' line [0-9]+ |^[\w.-]+\.md:|Error|^FAIL|FAILED' <<<"$plan" >&2 || echo "$plan" >&2
    fail "check-kani-plan"
fi

# An edit to a line that a mutation of the Lean catalogs replaces fails this.
echo "check-before-commit: check-crates-aeneas --check"
python3 scripts/check-crates-aeneas.py --check || fail "the catalogs of scripts/check-crates-aeneas.py"
python3 scripts/test_crates_aeneas.py 2> /dev/null || fail "scripts/test_crates_aeneas.py"
python3 scripts/test_changed_proofs.py 2> /dev/null || fail "scripts/test_changed_proofs.py"
python3 scripts/test_unshown.py 2> /dev/null || fail "scripts/test_unshown.py"

# Only a note: whether the generated programs changed takes a build and the Aeneas fork to see.
for branch in proofs main; do
    if base=$(git merge-base HEAD "origin/$branch" 2>/dev/null); then
        echo "check-before-commit: changed-proofs --copied (since origin/$branch)"
        python3 scripts/changed-proofs.py --copied "$base" || fail "changed-proofs"
        break
    fi
done

echo "check-before-commit: check-format"
wait "$format" || {
    cat "$format_log" >&2
    fail "check-format"
}

if ! $quick; then
    echo "check-before-commit: cargo clippy --release --workspace --all-targets"
    clippy=$(cargo clippy --release --workspace --all-targets 2>&1)
    status=$?
    if ((status != 0)) || grep -qE '^(warning|error)' <<<"$clippy"; then
        grep -E '^(warning|error)' -A8 <<<"$clippy" | head -80 >&2
        fail "clippy"
    fi
    # Clippy does not see the programs of the proof tests. This reads what it left.
    echo "check-before-commit: check-proof-probes"
    python3 scripts/check-proof-probes.py || fail "check-proof-probes"
    # Nor does it see cfg(kani).
    echo "check-before-commit: check-kani-compile"
    python3 scripts/check-kani-compile.py || fail "check-kani-compile"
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
