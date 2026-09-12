# CLI-only compiler graph lifetime (2026-09-13)

The Wasm CLI now reuses the project's one-shot resource-lifetime policy for
completed embedded LLVM graphs. After output callbacks, cache operations and
diagnostics finish, the graph is made unreachable and reclaimed by process
exit. The separate worker already used this policy. Both CLI entry points opt
in explicitly through `run_one_shot`; ordinary `bald_wasm::run` and default
worker requests continue per-call destruction. No LLVM handles escape to Rust,
no completed request or output is cached, and final module validation remains.

## Isolated control

Same plain-release CLI executable and LLVM library, comparing the prior worker
that cleans up with the new worker that honors the explicit lifetime request.
Eight paired samples per metric, two warmups/RSS observations, four workers on
CPUs24–31. Timings include process exit/reaping, so OS reclamation is not hidden
outside the measurement. Outputs and warm cache bytes/mtimes remain identical.

| Case | Cleanup ms | One-shot ms | Instructions before → after |
| --- | ---: | ---: | ---: |
| C++ | 44.540 | 42.926 | 261.423M → 256.725M |
| JSON32 | 55.816 | 53.360 | 346.252M → 340.735M |
| JSON64 | 55.462 | 53.070 | 349.304M → 343.794M |

Warm peak RSS did not increase in these small samples. More demanding controls
do show a modest memory cost; one observation per arm is a screen, not a memory
distribution or timing acceptance test:

| Fresh/multi-round case | Cleanup peak KiB | One-shot peak KiB |
| --- | ---: | ---: |
| Lua32 full LTO | 221756 | 220984 |
| Lua32 ThinLTO | 165692 | 166460 |
| SQLite32 full LTO | 335344 | 336880 |
| SQLite32 ThinLTO | 331836 | 334428 |
| Forced retirement full LTO | 84204 | 86512 |
| Forced retirement ThinLTO | 86512 | 88068 |

All fresh application checks pass with identical before/after output. Both
retirement fixtures still perform at least two code-generation rounds and
produce identical output. Retained graphs can accumulate over multiple rounds,
so this policy is intentionally not the default for a reusable library host.

## Optimized screen

Fresh Rust PGO, unchanged pristine SDK LLVM profile, eight pairs per metric,
two warmups/RSS observations, four workers on CPUs24–31. Runtime and requested
export checks pass against all references; Bald's output and existing caches
are byte-identical to the prior packed-resolution candidate.

| Case | Bald ms | SDK22 ms | SDK22 + rpmalloc ms | LLVM23 snapshot ms |
| --- | ---: | ---: | ---: | ---: |
| C++ | 42.698 | 46.681 | 45.649 | 157.215 |
| Lua64 | 32.582 | 35.871 | 34.247 | 157.663 |
| zlib64 | 18.702 | 25.628 | 24.801 | 140.364 |
| JSON32 | 51.554 | 55.297 | 51.948 | 168.219 |
| JSON64 | 52.062 | 63.794 | 53.184 | 171.664 |
| SQLite32 | 33.958 | 36.997 | 36.813 | 157.474 |

All six medians are ahead, but JSON32's lead over the tuned SDK is under 1%.
This is not yet robust evidence of comprehensive leadership. Untuned SDK
JSON64 remains variable; the tuned reference is the harder comparison. All
eleven native/partial-final fixtures also beat SDK22 and LLVM23 in a separate
six-pair, two-worker screen with runtime/export and exact-output checks.

The follow-up four-pair screen covers C++/JSON32/JSON64 with two, eight and
affinity-constrained default workers. All outputs are identical across worker
counts and runtime/export/cache checks pass. Two-worker JSON32 still loses
55.641 vs 55.162 ms to the tuned SDK. The remaining eight rows lead both SDK
arms by their median, but several margins are small. These data reinforce the
need for further work rather than a world-fastest claim.

## Validation and provenance

175 integration tests pass (nine optional skips), 36 Wasm unit tests, 12 LLVM
tests including repeated default-library requests, strict clippy, package
relocation and 52 isolated links without host LLVM. The default lifetime option
is explicitly tested as per-call cleanup. Older workers safely ignore the new
request field and retain their previous behavior.

Rust training again uses the existing native corpus, Lua/zlib and separate
regex inputs, excluding comparison C++ iostream, JSON and SQLite sources while
acknowledging runtime-library overlap. It retains 29,748 unchanged and 17,536
fresh records. The repository-wide profile remains unchanged.

Source/toolchain key:
`eeeefe6d06c6b2d6987e737d564058972d13ef0b9944546f1e0c88a9562d9e9e`.
Retained Rust profile SHA256:
`908693b2270f2a529f0a016a09e09716521c93e9b85293fe31c96d3f0606170d`.
Optimized package:
`/tmp/bald-wasm-hostlto.CvvsHG/cli-lifetime-pgo-package`.
Training/build root: `/tmp/bald-wasm-rust-lifetime.x6kqML`.
Raw records and replay helpers accompany this report in
`cli-compiler-lifetime-records.tar.gz`.
