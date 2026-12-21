#!/bin/bash
# Run as a separate process so a failed probe always stops the check.
set -euo pipefail
scripts=$(cd "$(dirname "$0")" && pwd)
source "$scripts/cloud-bench-env.sh"
cd /workspace/bench-cloud
case "$1" in
llvm)
    [[ $(llvm-config --version) == 22.1.8 ]]
    [[ $(clang --version) == *"version 22.1.8 "* ]]
    [[ $(ld.lld --version) == *"LLD 22.1.8 "* ]]
    probe=$(mktemp -d)
    trap 'rm -f "$probe/check"; rmdir "$probe"' EXIT
    clang++ -fuse-ld=lld -I"$(llvm-config --includedir)" -x c++ - -o "$probe/check" <<'CPP'
#include <llvm/Config/llvm-config.h>
int main() { return LLVM_VERSION_MAJOR != 22; }
CPP
    "$probe/check"
;;
rust)
    # Probe the same directory override as the release build, not rustup's default.
    cd "$scripts/.."
    export RUSTUP_AUTO_INSTALL=0
    channel=$(sed -n 's/^channel = "\(.*\)"$/\1/p' rust-toolchain.toml)
    [[ -n $channel && $(rustc --version) == "rustc $channel "* ]]
    cargo --version
    rustfmt --version
    cargo-clippy --version
    "$(rustc --print sysroot)/lib/rustlib/$(rustc -vV | sed -n 's/^host: //p')/bin/llvm-objdump" --version >/dev/null
    if [[ ${2:-} == --validation ]]; then exit 0; fi
    # Historical benchmark campaigns also need this older toolchain.
    [[ $(rustup run 1.98.0 rustc --version) == "rustc 1.98.0 "* ]]
    rustup run 1.98.0 cargo --version
;;
python)
    [[ $(uv --version) == "uv 0.12.8 "* ]]
    [[ $(uv run --offline --managed-python --no-project python --version) == "Python 3.13.15" ]]
;;
*) exit 2 ;;
esac
