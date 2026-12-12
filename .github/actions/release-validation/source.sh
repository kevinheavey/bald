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

# The build runs inside this container, so the host runner's ImageVersion
# can be missing or change even when the build environment is identical.
if [[ "${RELEASE_BUILD_IMAGE:-}" =~ @sha256:[a-f0-9]{64}$ ]]; then
    key=$({
        sha256sum < "$archive"
        git ls-tree -rz HEAD -- .github/actions/{release-validation,pinned-ubuntu,linux-llvm} .github/workflows/ci.yml
        printf '%s\0' "$RUNNER_OS" "$RUNNER_ARCH" "$RELEASE_BUILD_IMAGE" "$src"
        printf '%s\0' "${RUSTFLAGS:-}" "${CARGO_ENCODED_RUSTFLAGS:-}" "${LLVM_CONFIG:-}" \
            "${CC:-}" "${CXX:-}" "${CFLAGS:-}" "${CXXFLAGS:-}" "${LDFLAGS:-}"
        rustc -vV
        cargo -V
        # Include native tool and SDK upgrades from the container's apt snapshot.
        dpkg-query -W
    } | sha256sum)
    echo "key=${key%% *}" >> "$GITHUB_OUTPUT"
fi
