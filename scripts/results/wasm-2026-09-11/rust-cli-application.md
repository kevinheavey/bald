# Rust application acceptance

Baseline `82e84b07` passes the unmodified pulldown-cmark 0.13.4 CLI on
wasm32-wasip1. This extends the earlier small Rust allocator/stdout fixtures to
a complete Cargo application with checksum-pinned source and its upstream
`Cargo.lock`, built with `--locked`.

All 25 outputs pass 200 runtime checks: SDK wasm-ld plus both bald entry points,
direct and partial, across optimized, optimized-debug, unoptimized-debug, full
LTO and ThinLTO builds. Each output runs four workloads in Node and Wasmtime:

- Exact HTML for headings, bold text, Unicode and entity escaping.
- The same exact-output workload repeated 4,096 times, exercising allocation
  and buffered stdin/stdout beyond small examples.
- Table, strikethrough and task-list extensions, checked for required markup
  and compared with the reference linker output.
- A rejected broken link, requiring exit code 1 and the expected diagnostic.

Rust performs full/ThinLTO during compilation; these are not tests of bald's
LLVM bitcode worker. No production linker defect was found or production code
changed. This is application compatibility coverage, not the complete upstream
CommonMark conformance suite or Rust memory64/WASIp2 support.

The [result](rust-cli-application.json) retains compiler/runtime identities,
source and lockfile hashes, linker hashes, and per-output/per-check evidence.
Records are grouped by output; the harness's original report is one row per
runtime check. Build and execution command logs remain under the run directory.

## Reproduce

Install the wasm32-wasip1 target for the selected Rust compiler, then run:

```sh
RUSTUP_TOOLCHAIN=1.97.1 python3 scripts/test-wasm-rust-application.py \
  --linker /tmp/bald-acceptance-got-fix/bin/bald-wasm \
  --linker /tmp/bald-acceptance-got-fix/bin/bald \
  --reference /tmp/bald-wasm-emsdk/upstream/bin/wasm-ld \
  --wasmtime /tmp/wasmtime-v48.0.2-x86_64-linux/wasmtime \
  --node /tmp/bald-wasm-emsdk/node/24.19.0_64bit/bin/node \
  --directory /tmp/bald-rust-cli-acceptance
```

The recorded run used `--archive` with the matching cached crate and `--offline`;
these only select the source/dependency acquisition route. Without them the
runner downloads and verifies the same archive and Cargo fetches locked
dependencies. `--mode` can select individual build configurations. Explicit
`RUSTUP_TOOLCHAIN` avoids inheriting a different compiler from the temporary
build directory. Python syntax and diff checks pass.
