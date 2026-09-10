# Output layout and additional object/option coverage

The branch now handles arbitrary LLVM funcref/externref tables, preserves debug
names through partial output, emits LLVM's name metadata categories, and supports
module names, demangling, build IDs, lazy object groups, explicit feature policies,
newer duplicate-definition controls, custom memory pages and additional LTO controls.

Merged segments and omitted BSS payloads reduce output without changing input
relocation coordinates. Shared startup uses memory.fill for zero ranges; TLS
allocations remain independently initialized. Real Emscripten dlopen pthread
TLS with a dependency passes in wasm32 and memory64/table64, through a partial
link with the host also linked by bald.

119 integration tests pass through each of the standalone and unified entry
points.
Emscripten C/C++, exceptions, memory64 and pthread workloads pass directly and
through partial links. Clippy passes with warnings denied and all seven Rust unit tests pass. SDK
comparisons validate newer options absent from system LLVM 18. Build-ID SHA-1
is independently recomputed from the output and its placeholder.

Three alternating samples measured retired user-mode instructions, with 100%
counter running time. Release binary hashes and commands are in the JSON reports.
No wall-clock claim is made on the busy host.

| 512-object fixture | bald instructions | LLD 18 instructions | bald bytes | LLD bytes |
| --- | ---: | ---: | ---: | ---: |
| Static | 19,592,065 | 47,358,722 | 7,725 | 7,732 |
| Shared TLS library | 33,863,376 | 56,587,350 | 20,317 | 20,237 |

The shared TLS output was 36,454 bytes before segment merging. These fixtures
measure specific workloads, not every program's performance.
