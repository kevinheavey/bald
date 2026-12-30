#!/usr/bin/env bash
# Check the production decisions independently of the lookup tables.
# With LEAN_PATH, VersionSelection and its imports are there already.
# Usage: scripts/check-version-rules-aeneas.sh /path/to/pinned/aeneas
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
fork=$(cd "${1:?supply the Aeneas checkout}" && pwd)
"$root/scripts/check-aeneas-build.sh" "$fork"
"$root/scripts/check-lean-version.sh" "$fork/backends/lean/lean-toolchain"
libs=$(cd "$fork/backends/lean" && unset LEAN_PATH && lake env printenv LEAN_PATH)
lean=$(cd "$fork/backends/lean" && lean --print-prefix)/bin/lean
export RUSTUP_TOOLCHAIN=nightly-2026-11-25 CHARON_TOOLCHAIN_IS_IN_PATH=1
export LD_LIBRARY_PATH="$(rustc --print sysroot)/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [[ -n ${LEAN_PATH-} ]]; then
    ref=$(cd "$LEAN_PATH" && pwd)
else
    ref=$tmp/reference
    mkdir "$ref"
    (cd "$root/verification" && LEAN_PATH=$ref python3 "$root/scripts/compile-lean.py" --deps VersionSelection)
fi
src="$root/crates/bald-version-script/src/decision.rs"
for flag in yes no; do
    echo "Version decisions, overflow checks and debug assertions: $flag"
    mkdir "$tmp/$flag"
    cd "$tmp/$flag"
    "$fork/charon/bin/charon" rustc --preset=aeneas --sysroot default --no-doc-comments \
        --dest-file "$PWD/version_rules.llbc" -- --crate-name version_rules --crate-type lib \
        --edition 2024 "-Coverflow-checks=$flag" "-Cdebug-assertions=$flag" "$src"
    "$fork/bin/aeneas" -backend lean -checks -all-computable -no-progress-bar -sequential \
        -abort-on-error -strict-joins -filter-trait-methods -dest . version_rules.llbc
    if grep -nE '(^|[[:space:]])(axiom|opaque|sorry|admit|native_decide|bv_decide)\b' VersionRules.lean; then
        exit 1
    fi
    export LEAN_PATH="$PWD:$ref:$libs"
    cp "$root/verification/aeneas"/VersionRule{Proofs,Join}.lean .
    for module in VersionRules VersionRuleProofs VersionRuleJoin; do
        "$lean" -DwarningAsError=true -o "$module.olean" "$module.lean"
    done
done
