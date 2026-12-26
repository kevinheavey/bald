#!/usr/bin/env bash
# Refuse a fork of Aeneas at another commit than the pinned one, and also tools in it that were
# built from another commit: they can translate differently, and proofs pass or fail for no reason.
set -euo pipefail
fork=$(cd "$1" && pwd)
pin=$(sed -n 's/^pin=//p' "$(dirname "$0")/check-relr-aeneas.sh")
charon=$(tail -1 "$fork/charon-pin")
if [[ $(git -C "$fork" rev-parse HEAD) != "$pin" || $(git -C "$fork/charon" rev-parse HEAD) != "$charon" ]]; then
    echo "Expected kevinheavey/aeneas at $pin and its pinned Charon" >&2
    exit 1
fi
if [[ ! -x $fork/bin/aeneas || ! -x $fork/charon/bin/charon ]]; then
    echo "Build Charon and Aeneas first: scripts/setup-aeneas.sh $fork" >&2
    exit 1
fi
# built NAME VERSION COMMIT: whether the version names the commit, which it can abbreviate.
built() {
    [[ $2 =~ ^[0-9a-f]{7,40}$ && $3 == "$2"* ]] && return
    echo "$fork has a build of $1 from ${2:-an unknown commit}, not from $3. Run scripts/setup-aeneas.sh $fork" >&2
    exit 1
}
version=$("$fork/bin/aeneas" -version)
built Aeneas "${version#aeneas }" "$pin"
version=$("$fork/charon/bin/charon" version)
version=${version##*\(}
built Charon "${version%\)}" "$charon"
# Aeneas is also built from a patched copy of Charon's OCaml library. A plain `dune build` after
# a change of the commit keeps the copy of the old one, and the version doesn't show that.
library=$(mktemp -d)
trap 'rm -rf "$library"' EXIT
mkdir "$library/charon-ml"
cp "$fork/charon/dune-project" "$library/"
cp -R "$fork"/charon/charon-ml/{name_matcher_parser,src} "$library/charon-ml/"
patch -s -F 0 -d "$library" -p1 <"$fork/scripts/charon-ml.patch"
if ! diff -qr -x .generated-by-aeneas "$library" "$fork/.charon-ml" >&2; then
    echo "$fork/.charon-ml is not the library of $pin. Run scripts/setup-aeneas.sh $fork" >&2
    exit 1
fi
