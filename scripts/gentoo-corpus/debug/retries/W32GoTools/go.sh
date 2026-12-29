#!/bin/bash
# Portage and the eclass reset environment variables between phases.
set -eu
export GOTOOLCHAIN=local GOPROXY=off GOSUMDB=off GOENV=off GOVCS='*:off'
export CGO_ENABLED=1 CC=/usr/bin/w32-cc
export CGO_CFLAGS='-O0 -g -pipe' CGO_CXXFLAGS='-O0 -g -pipe'
export CGO_LDFLAGS="${LDFLAGS:--Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs}"
args=()
for arg; do
    # Retain git-bug's version assignments but keep the symbols and DWARF.
    if [[ $arg == '-s -w -X github.com/git-bug/git-bug/commands.GitLastTag='* ]]; then
        arg=${arg#-s -w }
    fi
    args+=("$arg")
done
exec /opt/go/bin/go "${args[@]}"
