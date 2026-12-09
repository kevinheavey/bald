#!/usr/bin/env bash
# Resume a Cargo build as on a developer's worktree. rsync keeps the mtimes
# of byte-identical inputs and writes changed inputs after the restored build.
set -euo pipefail

if [[ "$RUNNER_OS" != macOS ]]; then
    exec scripts/test-all.sh --workspace-tests "$@"
fi

checkout=$PWD
work="${RUNNER_TEMP:?}/bald-${TEST_SUITE:?}-build"
archive="$RUNNER_TEMP/bald-test-build.tar.zst"
mkdir -p "$work"
if [[ -f "$archive" ]] && ! (zstd -dc --long=27 "$archive" | tar -xf - -C "$work"); then
    echo "::warning::Could not unpack the test build, compiling from scratch"
    rm -rf "$work" "$archive"
    mkdir -p "$work"
fi
rsync -rlpc --delete --exclude='/.git' --exclude='/target' "$checkout/" "$work/"
printf 'gitdir: %s\n' "$(git rev-parse --absolute-git-dir)" > "$work/.git"
cd "$work"

if [[ ! -f "$archive" && "${PUBLISH_BUILD:-false}" == true ]]; then
    # Snapshot before tests can create fixtures. Only tracked files and Cargo
    # outputs are included, so the checkout's .git and credentials stay out.
    BALD_REQUIRE_NATIVE_LTO=1 cargo test --locked --profile ci-test --no-run "$@" --quiet
    if { git ls-files -z && printf 'target/ci-test\0'; } |
        tar -cf - --format=pax --null -T - | zstd -T0 -1 --long=27 -o "$archive.tmp"; then
        mv "$archive.tmp" "$archive"
        echo "snapshot=true" >> "$GITHUB_OUTPUT"
    else
        rm -f "$archive.tmp"
        echo "::warning::Could not save the test build"
    fi
fi

exec scripts/test-all.sh --workspace-tests "$@"
