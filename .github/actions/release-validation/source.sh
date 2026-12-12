#!/usr/bin/env bash
set -eu -o pipefail

# Build from the release source set, including Cargo's host configuration.
inputs=(Cargo.toml Cargo.lock rust-toolchain.toml .cargo crates third-party LICENSE scripts/link-ordered.sh)
# Integration tests run from the checkout. Exclude them from both the build
# and its key. Cargo still needs to discover explicitly named [[test]] targets
# without a path, even for --bin. The bald manifest gives explicit paths.
inputs+=(':(exclude)crates/bald/tests')
while IFS= read -r manifest; do
    crate=${manifest#HEAD:}
    inputs+=(":(exclude)${crate%/Cargo.toml}/tests")
done < <(git grep -L -F '[[test]]' HEAD -- ':(glob)crates/*/Cargo.toml')
src="$RUNNER_TEMP/bald-release-source"
archive="$RUNNER_TEMP/bald-release-source.tar"
# A tree and fixed mtimes keep unrelated commit IDs and dates out of the tar.
git archive --mtime=2000-01-01T00:00:00Z -o "$archive" 'HEAD^{tree}' -- "${inputs[@]}"

# The pinned Ubuntu container is independent of the host runner image.
# On macOS require the exact hosted image as well as the selected SDKs.
if [[ "$RUNNER_OS" == macOS ]]; then
    [[ -n "${ImageVersion:-}" ]] || exit 0
elif [[ ! "${RELEASE_BUILD_IMAGE:-}" =~ @sha256:[a-f0-9]{64}$ ]]; then
    exit 0
fi

key=$({
    shasum -a 256 < "$archive"
    printf '%s\0' "$RUNNER_OS" "$RUNNER_ARCH" "$src"
    printf '%s\0' "${RUSTFLAGS:-}" "${CARGO_ENCODED_RUSTFLAGS:-}" "${LLVM_CONFIG:-}" \
        "${CC:-}" "${CXX:-}" "${CFLAGS:-}" "${CXXFLAGS:-}" "${LDFLAGS:-}"
    rustc -vV
    cargo -V
    if [[ "$RUNNER_OS" == macOS ]]; then
        git ls-tree -rz HEAD -- .github/actions/{release-validation,pinned-macos} .github/workflows/ci-macos.yml
        printf '%s\0' "$ImageVersion" "$DEVELOPER_DIR" "${SDKROOT:-}" "${MACOSX_DEPLOYMENT_TARGET:-}"
        xcodebuild -version
        xcrun --show-sdk-path
        xcrun --show-sdk-version
        llvm-config --prefix --version
        clang --version
    else
        git ls-tree -rz HEAD -- .github/actions/{release-validation,pinned-ubuntu,linux-llvm} .github/workflows/ci.yml
        printf '%s\0' "$RELEASE_BUILD_IMAGE"
        dpkg-query -W
    fi
} | shasum -a 256)
echo "key=${key%% *}" >> "$GITHUB_OUTPUT"
