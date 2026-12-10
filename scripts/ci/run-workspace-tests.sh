#!/usr/bin/env bash
# Resume a Cargo build as on a developer's worktree. rsync keeps the mtimes
# of byte-identical inputs and writes changed inputs after the restored build.
set -euo pipefail

if [[ "$RUNNER_OS" != macOS && "$TEST_SUITE" != workspace ]]; then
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

if [[ "${PUBLISH_BUILD:-false}" == true ]]; then
    # Build before tests can create fixtures. Refresh a restored snapshot when
    # subsequent runs would otherwise repeat at least a minute of compilation.
    start=$SECONDS
    artifacts="$RUNNER_TEMP/bald-test-artifacts.jsonl"
    scripts/test-all.sh --workspace-tests --no-run "$@" --quiet --message-format=json-render-diagnostics > "$artifacts"
    elapsed=$((SECONDS - start))
    echo "Preparing the $RUNNER_OS test binaries took ${elapsed}s"
    if [[ ! -f "$archive" ]] || (( elapsed >= 60 )); then
        # Omit retired harnesses that Cargo left in the restored target directory.
        excludes="$RUNNER_TEMP/bald-test-excludes.txt"
        if ! python3 scripts/ci/inactive-test-builds.py < "$artifacts" > "$excludes"; then
            echo "::warning::Could not identify inactive test builds, saving the full snapshot"
            : > "$excludes"
        fi
        echo "Omitting $(awk 'END { print NR }' "$excludes") inactive test builds from the snapshot"
        rm -f "$archive"
        if { git ls-files -z && printf 'target/ci-test\0'; } |
            tar -cf - --format=pax --exclude-from="$excludes" --null -T - | zstd -T0 -1 --long=27 -o "$archive.tmp"; then
            mv "$archive.tmp" "$archive"
            echo "snapshot=true" >> "$GITHUB_OUTPUT"
        else
            rm -f "$archive.tmp"
            echo "::warning::Could not save the test build"
        fi
    fi
fi

exec scripts/test-all.sh --workspace-tests "$@"
