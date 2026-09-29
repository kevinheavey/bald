# Application acceptance after the startup fix

Production baseline `042583c1` passed all requested application checks. No new
linker defect was found, and no production code or feature switches were added.

| Application coverage | Output variants | Runtime checks |
|---|---:|---:|
| Emscripten zlib 1.3.2, Lua 5.5.1, nlohmann/json 3.12.0 | 150 | 150 |
| Lua 5.5.1 upstream portable suite on WASI SDK 33 | 10 | 20 |
| Rust pulldown-cmark 0.13.4 CLI | 25 | 200 |
| Total | 185 | 370 |

Every configuration includes a direct upstream wasm-ld reference and both bald
entry points, each direct and through a partial link. Of the 185 output variants,
148 use bald and 37 use the reference linker.

The Emscripten matrix covers wasm32 and memory64, optimized, optimized-debug,
unoptimized-debug, full LTO and ThinLTO. The C++ JSON workload includes caught
exceptions, text/binary serialization, patches and parsing. The package pairs
the current bald binaries with the matching LLVM 22 backend rebuilt from source.

The upstream Lua run covers optimized and unoptimized-debug wasm32-wasip1
builds in Node 24.19.0 and Wasmtime 48.0.2. It retains the existing documented
`_port=true`, `_soft=true`, no internal C module `T`, and WASI port configuration;
this is not the complete unrestricted Lua suite. The broader Emscripten workloads
also remain selected application workloads rather than complete upstream suites.

The [C/C++ and Lua evidence](post-startup-applications.json) groups output records
by configuration, retaining source, fixture and output hashes and tool versions.
The separate [Rust report](rust-cli-application.md) describes its 25 outputs and
200 checks, including expected nonzero exits for rejected broken links. Full
command/runtime logs remain in the local run directories. This is compatibility
evidence, not a performance comparison or a claim about all applications.

## Reproduce C/C++ and upstream Lua

```sh
python3 scripts/test-wasm-applications.py --sdk /tmp/bald-wasm-emsdk \
  --linker /tmp/bald-acceptance-got-fix/bin/bald-wasm \
  --linker /tmp/bald-acceptance-got-fix/bin/bald \
  --directory /tmp/bald-post-startup-applications

python3 scripts/test-wasm-applications.py --sdk /tmp/bald-wasm-emsdk \
  --wasi-sdk /tmp/bald-lua-wasi-sdk33/root/opt/wasi-sdk \
  --wasi-only --case lua --lua-tests --mode native --mode unoptimized \
  --linker /tmp/bald-acceptance-got-fix/bin/bald-wasm \
  --linker /tmp/bald-acceptance-got-fix/bin/bald \
  --wasmtime /tmp/wasmtime-v48.0.2-x86_64-linux/wasmtime \
  --directory /tmp/bald-post-startup-lua-upstream
```

The existing harnesses were unchanged. Only the new Rust harness and acceptance
evidence were committed. No hosted workflow was dispatched or modified.
