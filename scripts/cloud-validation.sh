#!/usr/bin/env bash
# Strict validation preparation. Only the no-argument startup wrapper recovers.
set -euo pipefail
cd "$(dirname "$0")/.."
unset RUSTUP_TOOLCHAIN
source scripts/cloud-bench-env.sh
mkdir -p /workspace/bench-cloud /workspace/tooling
# Activate a snapshot copy, so switching branches cannot execute new checkout
# code in every future shell. Login and interactive Bash use different files.
activation=/workspace/tooling/activate-bald.sh
tmp=$(mktemp "$activation.XXXXXXXX")
trap 'rm -f "$tmp"' EXIT
cat scripts/cloud-bench-env.sh scripts/cloud-validation-env.sh > "$tmp"
bash -n "$tmp"
mv -f "$tmp" "$activation"
hook="[ ! -r $activation ] || . $activation"
for profile in "$HOME/.profile" "$HOME/.bashrc"; do
    if ! grep -Fqx "$hook" "$profile" 2>/dev/null; then
        printf '\n%s\n' "$hook" >> "$profile" || echo "Cannot update $profile" >&2
    fi
done

bash scripts/cloud-bench-tools.sh --validation
bash scripts/install-nextest.sh
if [[ ${1:-} == --extended ]]; then
    rustup target add aarch64-unknown-linux-gnu x86_64-pc-windows-msvc x86_64-pc-windows-gnu i686-pc-windows-gnu
    bash scripts/cloud-validation-extras.sh
fi
source scripts/cloud-validation-env.sh
cargo nextest --version
# Use the test harness's source stamp and lock. A warm run reuses the helper.
cargo run --quiet --locked --profile ci-test -p bald-test-support-lto --example prepare_helper
# Exercise actual tests without overwriting a previous nextest JUnit report.
cargo test --quiet --locked --profile ci-test -p bald-elf-relr --test scan_runs
if [[ ${1:-} == --extended ]]; then
    bash scripts/cloud-validation-probe.sh
elif [[ ! -f /workspace/tooling/validation/.complete ]]; then
    echo "Core tools only. Run scripts/setup-cloud-bench.sh --extended for cross-platform validation."
fi
echo "Cloud validation tools ready."
