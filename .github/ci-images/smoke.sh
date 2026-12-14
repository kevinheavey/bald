#!/usr/bin/env bash
# Check the toolchain without network access or the builder's HOME.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
git --version
python3 -m venv venv
rustc -Vv
cargo clippy --version
cargo fmt --version
echo 'fn main() {}' | rustc - -o native
./native
if [[ "$1" == validation ]]; then
    llvm-config --version
    ld.lld --version
    wine --version
    dpkg-query -W wine32:i386
    echo 'int main(void) { return 0; }' > probe.c
    for arch in x86_64 i686; do
        "$arch-w64-mingw32-gcc" probe.c -o "$arch.exe"
        "$arch-w64-mingw32-g++" probe.c -o "$arch-cxx.exe"
    done
    aarch64-linux-gnu-gcc -static probe.c -o arm
    qemu-aarch64-static ./arm
fi
