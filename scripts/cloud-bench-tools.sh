#!/bin/bash
set -euo pipefail
scripts=$(cd "$(dirname "$0")" && pwd)
TOOLING=/workspace/tooling
mkdir -p "$TOOLING"/{bin,apt/archives,llvm,cargo}
# SHA-256 and pool paths from the signed 2026-09-12 Debian trixie index.
# The rolling package index no longer lists this exact LLVM release.
verify_archives() (
    cd "$TOOLING/apt/archives"
    if ! sha256sum --strict --quiet -c "$scripts/cloud-bench.sha256"; then
        echo 'Restore the missing or damaged .deb files from the original snapshot before refreshing.' >&2
        exit 1
    fi
)
if [[ ${1:-} != --validation ]]; then verify_archives; fi
cd "$TOOLING"
if [ ! -f cargo/config.toml ]; then
    printf '[build]\njobs = 4\n' > cargo/config.toml
fi
source "$scripts/cloud-bench-env.sh"
if ! bash "$scripts/cloud-bench-check.sh" llvm; then
    if [[ ${1:-} == --validation ]]; then verify_archives; fi
    echo "Restoring LLVM from verified packages."
    while read -r digest archive; do
        dpkg-deb -x "apt/archives/$archive" llvm
    done < "$scripts/cloud-bench.sha256"
    bash "$scripts/cloud-bench-check.sh" llvm
fi
if ! bash "$scripts/cloud-bench-check.sh" rust "$@"; then
    if ! command -v rustup >/dev/null; then
        curl -fsSL https://sh.rustup.rs -o rustup-init.sh
        bash rustup-init.sh -y --no-modify-path --default-toolchain none
    fi
    # With no toolchain argument rustup reads the channel, profile and components
    # from the checkout's rust-toolchain.toml.
    (cd "$scripts/.." && rustup toolchain install --no-self-update)
    if [[ ${1:-} != --validation ]]; then
        rustup toolchain install 1.98.0 --profile minimal --no-self-update --no-update
    fi
    bash "$scripts/cloud-bench-check.sh" rust "$@"
fi
if ! bash "$scripts/cloud-bench-check.sh" python; then
    uv venv --allow-existing --python /opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3 "$TOOLING/uv-bootstrap"
    uv pip install --python "$TOOLING/uv-bootstrap/bin/python" 'uv==0.12.8'
    ln -sfn "$TOOLING/uv-bootstrap/bin/uv" "$TOOLING/bin/uv"
    uv python install 3.13.15
    bash "$scripts/cloud-bench-check.sh" python
fi
echo "Verified pinned toolchains."
