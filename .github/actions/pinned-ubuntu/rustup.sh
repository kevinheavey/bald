#!/usr/bin/env bash
set -euo pipefail
# rustup 1.29.3, checked against its published SHA-256; the toolchain
# itself is rust-toolchain.toml's.
case "$(uname -m)" in
  x86_64) target=x86_64-unknown-linux-gnu
          sum=b1c8cb14e30889e7e2999e6b69e62d9e9b9ffc0f4df8180564d306d9680e6c55 ;;
  aarch64) target=aarch64-unknown-linux-gnu
           sum=9f608c142e0e38a78957d0661ba1dfaf0b6fb37184cfaa4b9a0aa57af6184282 ;;
  *) echo "no pinned rustup for $(uname -m)" >&2; exit 1 ;;
esac
curl --proto '=https' --tlsv1.2 -sSfL --retry 3 --retry-all-errors -o "$RUNNER_TEMP/rustup-init" \
  "https://static.rust-lang.org/rustup/archive/1.29.3/$target/rustup-init"
echo "$sum  $RUNNER_TEMP/rustup-init" | sha256sum -c --quiet
chmod +x "$RUNNER_TEMP/rustup-init"
"$RUNNER_TEMP/rustup-init" -y --profile minimal --default-toolchain none --no-modify-path
