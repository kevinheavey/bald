#!/usr/bin/env bash
# Run against a private, warm scripts/setup-aeneas.sh --cloud FORK in saved bald.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
fork=$(cd "${1:?expected a warm cloud fork}" && pwd)
"$root/scripts/check-aeneas-build.sh" "$fork"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

# A previous successful build must not mask a failed Cargo invocation. Check
# the actual build environment even if the caller normally builds incrementally.
(
    export out CARGO_INCREMENTAL=1
    cargo() {
        echo "$CARGO_INCREMENTAL $CARGO_PROFILE_DEV_OPT_LEVEL $CARGO_PROFILE_DEV_DEBUG $*" >"$out/cargo"
        return 1
    }
    export -f cargo
    if "$root/scripts/setup-aeneas.sh" --cloud "$fork" >"$out/log" 2>&1; then
        echo 'setup ignored failed Charon build' >&2
        exit 1
    fi
    grep -Fx 'setup-aeneas: charon_tools failed' "$out/log"
    grep -Fx '0 2 0 build --locked --manifest-path charon/charon/Cargo.toml --bin charon --bin charon-driver --no-default-features --features rustc' "$out/cargo"
)

# Exercise the pin and patched-library guards without editing the warm fork.
copy=$out/copy
git -c advice.detachedHead=false clone -q --no-local --depth 1 "$fork" "$copy"
git -c advice.detachedHead=false clone -q --no-local --depth 1 "$fork/charon" "$copy/charon"
cp -R "$fork/bin" "$copy/bin"
cp -R "$fork/charon/bin" "$copy/charon/bin"
cp -R "$fork/.charon-ml" "$copy/"
"$root/scripts/check-aeneas-build.sh" "$copy"
touch "$copy/.charon-ml/extra"
if "$root/scripts/check-aeneas-build.sh" "$copy" >"$out/library" 2>&1; then
    echo 'accepted stale Charon library' >&2
    exit 1
fi
grep -F 'is not the library' "$out/library"

echo dirty >>"$copy/charon-pin"
if "$root/scripts/setup-aeneas.sh" --cloud "$copy" >"$out/dirty" 2>&1; then
    echo 'accepted dirty fork' >&2
    exit 1
fi
grep -F 'charon-pin' "$out/dirty"
