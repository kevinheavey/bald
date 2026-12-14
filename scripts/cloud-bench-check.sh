#!/bin/bash
# Run as a separate process so a failed probe always stops the check.
set -euo pipefail
source "$(dirname "$0")/cloud-bench-env.sh"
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
    [[ $(rustc --version) == "rustc 1.99.0 "* ]]
    for version in 1.99.0 1.98.0; do
        [[ $(rustup run "$version" rustc --version) == "rustc $version "* ]]
        rustup run "$version" cargo --version
    done
    rustup run 1.99.0 rustfmt --version
    rustup run 1.99.0 cargo-clippy --version
    "$(rustc --print sysroot)/lib/rustlib/$(rustc -vV | sed -n 's/^host: //p')/bin/llvm-objdump" --version >/dev/null
;;
python)
    [[ $(uv --version) == "uv 0.12.8 "* ]]
    [[ $(uv run --offline --managed-python --no-project python --version) == "Python 3.13.15" ]]
;;
*) exit 2 ;;
esac
