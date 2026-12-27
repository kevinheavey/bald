#!/usr/bin/env bash
# Build the pinned Aeneas fork for the Rust to Lean proofs, in a Debian or
# Ubuntu cloud session:
#
#   scripts/setup-aeneas.sh [--cloud] [DIRECTORY]      # default ~/aeneas
#
# It follows .github/actions/aeneas/action.yml. Run it again after the pin
# moves, or after a failed download: finished steps are quick. The logs are
# in DIRECTORY/setup-logs.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cloud=false
if [[ ${1:-} == --cloud ]]; then
    cloud=true
    shift
    source /workspace/tooling/bald-env.sh
fi
mkdir -p "${1:-$HOME/aeneas}"
fork=$(cd "${1:-$HOME/aeneas}" && pwd)
toolchain=nightly-2026-11-25
pin=$(sed -n 's/^pin=//p' "$root/scripts/check-relr-aeneas.sh")
export PATH="$HOME/.cargo/bin:$PATH"
SUDO=
[ "$(id -u)" = 0 ] || SUDO=sudo

retry() {
    local delay
    for delay in 2 8 20; do
        "$@" && return
        sleep "$delay"
    done
    "$@"
}

# checkout DIRECTORY URL COMMIT
checkout() {
    [[ $3 =~ ^[0-9a-f]{40}$ ]] || { echo "Invalid commit: $3" >&2; exit 1; }
    git init -q "$1"
    if [ "$(git -C "$1" rev-parse -q --verify HEAD)" != "$3" ]; then
        retry git -C "$1" fetch -q --depth 1 "$2" "$3"
        git -C "$1" checkout -q --detach FETCH_HEAD
    fi
    [[ $(git -C "$1" rev-parse HEAD) == "$3" ]]
    git -C "$1" diff --exit-code HEAD --stat
}

charon_tools() {
    retry rustup toolchain install "$toolchain" --no-self-update --profile minimal --component rustc-dev,llvm-tools,rust-src
    # Cloud builds a fixed checkout. Skip rustc incremental state for edits;
    # Cargo still checks freshness and reuses unchanged builds on reruns.
    if $cloud; then export CARGO_INCREMENTAL=0; fi
    # As in CI: an optimized extractor that keeps its assertions.
    CARGO_PROFILE_DEV_OPT_LEVEL=2 CARGO_PROFILE_DEV_DEBUG=0 RUSTUP_TOOLCHAIN=$toolchain \
        cargo build --locked --manifest-path charon/charon/Cargo.toml \
        --bin charon --bin charon-driver --no-default-features --features rustc
    mkdir -p charon/bin
    cp --remove-destination charon/charon/target/debug/{charon,charon-driver} charon/bin/
}

ocaml_packages() {
    if $cloud; then
        cloud_opam
    else
        [ -d "${OPAMROOT:-$HOME/.opam}" ] || retry opam init -y --disable-sandboxing --bare
    fi
    opam switch list --short | grep -qx aeneas || retry opam switch create aeneas 5.3.0 -y
    retry opam install -y --switch=aeneas ./src/aeneas.opam --deps-only
}

lean_library() {
    local extra=()
    if $cloud; then
        cloud_lean
        # The CI cache also contains modules that only Bald imports.
        git -C "$root" grep -hE '^import (Batteries|Mathlib)(\.|$)' -- 'verification/aeneas/*.lean' |
            awk '{print $2}' | sort -u >"$tools/imports"
        mapfile -t extra <"$tools/imports"
    else
        bash "$root/scripts/install-lean.sh"
        cd backends/lean
        retry lake exe cache get
    fi
    lake build Aeneas Aeneas.Control.Boolean Aeneas.Control.Branches "${extra[@]}"
}

checkout "$fork" https://github.com/kevinheavey/aeneas.git "$pin"
checkout "$fork/charon" https://github.com/AeneasVerif/charon.git "$(tail -1 "$fork/charon-pin")"
cd "$fork"
if ! grep -Fxq "channel = \"$toolchain\"" charon/charon/rust-toolchain; then
    echo "Expected Charon to use $toolchain" >&2
    exit 1
fi
mkdir -p setup-logs
packages=(opam libgmp-dev m4 rsync)
if $cloud; then
    source "$root/scripts/setup-aeneas-cloud.sh"
    echo "Installing local build tools (see $fork/setup-logs/apt.log)"
    cloud_packages >setup-logs/apt.log 2>&1
elif ! dpkg -s "${packages[@]}" >/dev/null 2>&1; then
    $SUDO apt-get update -q >setup-logs/apt.log 2>&1 || true
    $SUDO env DEBIAN_FRONTEND=noninteractive apt-get install -y "${packages[@]}" >>setup-logs/apt.log 2>&1 ||
        { tail -20 setup-logs/apt.log >&2; exit 1; }
fi

steps=(charon_tools ocaml_packages lean_library)
pids=()
for step in "${steps[@]}"; do
    echo "Starting $step (see $fork/setup-logs/$step.log)"
    # A separate shell, because bash ignores errexit in a function whose
    # status is tested.
    (set -e; "$step") >"setup-logs/$step.log" 2>&1 &
    pids+=($!)
done
failed=
for i in "${!steps[@]}"; do
    if ! wait "${pids[i]}"; then
        failed=1
        echo "setup-aeneas: ${steps[i]} failed" >&2
        tail -20 "setup-logs/${steps[i]}.log" >&2
    fi
done
[ -z "$failed" ] || exit 1

# Dune needs the Charon library that this target prepares.
RUSTUP_TOOLCHAIN=$toolchain CHARON_TOOLCHAIN_IS_IN_PATH=1 make check-charon
(cd src && opam exec --switch=aeneas -- dune build main.exe)
mkdir -p bin
cp --remove-destination src/_build/default/main.exe bin/aeneas
"$root/scripts/check-aeneas-build.sh" "$fork"
if $cloud; then
    echo "source /workspace/tooling/bald-env.sh"
    printf 'export PATH=%q:$PATH CHARON_TOOLCHAIN_IS_IN_PATH=1\n' "$tools/lean/bin"
fi
echo "setup-aeneas: ready, for example: scripts/check-crates-aeneas.py $fork bumpalloc-classes"
