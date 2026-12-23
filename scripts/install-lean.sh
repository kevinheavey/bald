#!/usr/bin/env bash
# Install elan and the Lean release that lean-toolchain pins. The Aeneas
# library and mathlib are not included (see scripts/setup-aeneas.sh).
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
version=4.5.0
case "$(uname -m)" in
    x86_64) sum=797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4 ;;
    aarch64) sum=bcbd317af7c5b6a14c55cbaa601045f4bd2513ec36ae38cc0764bd894e270695 ;;
    *) echo "no pinned elan for $(uname -m)"; exit 0 ;;
esac
pin=$(cat "$ROOT/lean-toolchain")
bin="${ELAN_HOME:-$HOME/.elan}/bin"
if [ "$("$bin/elan" --version 2>/dev/null | awk '{print $2}')" != "$version" ]; then
    work=$(mktemp -d)
    trap 'rm -r -- "$work"' EXIT
    curl --proto '=https' --tlsv1.2 -sSfL --retry 3 -o "$work/elan.tar.gz" \
        "https://github.com/leanprover/elan/releases/download/v$version/elan-$(uname -m)-unknown-linux-gnu.tar.gz"
    if [ "$(sha256sum "$work/elan.tar.gz" | cut -d' ' -f1)" != "$sum" ]; then
        echo "setup: elan archive SHA-256 does not match $sum" >&2
        exit 1
    fi
    tar -xzf "$work/elan.tar.gz" -C "$work" elan-init
    "$work/elan-init" -y --no-modify-path --default-toolchain none
fi
# Downloads the toolchain if it is missing. As the default it also serves
# commands run outside the checkout, where elan does not see the pin.
"$bin/elan" default "$pin"

# Setup cannot change the sessions' PATH, so link elan's proxies into a
# directory that is already on it.
SUDO=
[ "$(id -u)" = 0 ] || SUDO=sudo
for tool in elan lean lake leanc; do
    $SUDO ln -sf "$bin/$tool" "/usr/local/bin/$tool"
done
"$ROOT/scripts/check-lean-version.sh"
lake --version
