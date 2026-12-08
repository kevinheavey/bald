#!/usr/bin/env bash
set -eu -o pipefail

# Build from the release source set, including Cargo's host configuration.
inputs=(Cargo.toml Cargo.lock rust-toolchain.toml .cargo crates third-party LICENSE scripts/link-ordered.sh)
# The bald package ships src, build.rs and symbol-order. Its integration suite
# runs from the checkout and does not participate in any release binary build.
inputs+=(':(exclude)crates/bald/tests')
src="$RUNNER_TEMP/bald-release-source"
mkdir "$src"
archive="$RUNNER_TEMP/bald-release-source.tar"
# A tree and fixed mtimes keep unrelated commit IDs and dates out of the tar.
git archive --mtime=2000-01-01T00:00:00Z -o "$archive" 'HEAD^{tree}' -- "${inputs[@]}"
tar -xf "$archive" -C "$src"

# Build from source whenever the runner image is unknown.
if [[ -n "${ImageVersion:-}" ]]; then
    key=$({
        sha256sum < "$archive"
        git ls-tree -rz HEAD -- .github/actions .github/workflows/ci.yml
        printf '%s\0' "$RUNNER_OS" "$RUNNER_ARCH" "$ImageVersion" "$src"
        printf '%s\0' "${RUSTFLAGS:-}" "${CARGO_ENCODED_RUSTFLAGS:-}" "${LLVM_CONFIG:-}" \
            "${CC:-}" "${CXX:-}" "${CFLAGS:-}" "${CXXFLAGS:-}" "${LDFLAGS:-}"
        rustc -vV
        cargo -V
        # The same Ubuntu image ships different kernel and VM packages on AWS
        # and Azure. Only the native build tools and SDKs affect this build.
        dpkg-query -W '*-dev' 'binutils*' 'clang*' 'libclang*' 'llvm*' 'libllvm*' 'lld*' \
            'gcc*' 'g++*' 'libgcc*' 'libstdc++*' 'libc6*' 'zlib1g*' 'libzstd*'
    } | sha256sum)
    echo "key=${key%% *}" >> "$GITHUB_OUTPUT"
fi
rm -f "$archive"
