#!/usr/bin/env bash
# Share the release CI pin between general Linux and cloud setup.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
nextest_job() {
    local action="$ROOT/.github/actions/nextest/action.yml" target version sum
    case "$(uname -m)" in
        x86_64) target=x86_64-unknown-linux-gnu ;;
        aarch64) target=aarch64-unknown-linux-gnu ;;
        *) echo "no pinned cargo-nextest for $(uname -m)"; return 0 ;;
    esac
    version=$(sed -n 's/^ *version=\([0-9.]*\)$/\1/p' "$action")
    sum=$(sed -n "s/.* target=$target sum=\([0-9a-f]\{64\}\) .*/\1/p" "$action")
    [ -n "$version" ] && [ -n "$sum" ] || {
        echo "setup: cannot read the pinned cargo-nextest from $action" >&2
        return 1
    }
    local bin="${CARGO_HOME:-$HOME/.cargo}/bin"
    if [ "$("$bin/cargo-nextest" nextest --version 2>/dev/null | head -1 | awk '{print $2}')" = "$version" ]; then
        echo "cargo-nextest $version already installed"
        return 0
    fi
    mkdir -p "$bin"
    archive=$(mktemp -d "$bin/.nextest.XXXXXXXX")
    trap 'rm -r -- "$archive"' EXIT
    curl --proto '=https' --tlsv1.2 -sSfL --retry 3 -o "$archive/release.tar.gz" \
        "https://github.com/nextest-rs/nextest/releases/download/cargo-nextest-$version/cargo-nextest-$version-$target.tar.gz"
    if [ "$(sha256sum "$archive/release.tar.gz" | cut -d' ' -f1)" != "$sum" ]; then
        echo "setup: cargo-nextest archive SHA-256 does not match $sum" >&2
        return 1
    fi
    tar -xzf "$archive/release.tar.gz" -C "$archive" cargo-nextest
    "$archive/cargo-nextest" nextest --version >/dev/null
    mv -f "$archive/cargo-nextest" "$bin/cargo-nextest"
    "$bin/cargo-nextest" nextest --version | sed -n '1p'
}
nextest_job
