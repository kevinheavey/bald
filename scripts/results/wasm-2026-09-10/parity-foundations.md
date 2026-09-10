# WebAssembly parity foundations

This stage adds imported function tables and table bases, distinct unresolved
symbol policies, PIC data imports through GOT.mem, and relocation compression.
Full wasm-ld parity remains tracked in `crates/bald-wasm/PARITY.md`.

Validation passed: 47 integration cases through both standalone and unified
entry points, five unit tests, and Clippy with warnings denied. Seven real
toolchain cases passed through each entry point: WASI C libc, Rust WASI std,
Rust bare wasm, Emscripten C, EM_JS, C++ standard library, and native exceptions.

## Instruction counts

Median of five whole-process `instructions:u` samples per configuration, with
100% counter running time. Inputs were warm and outputs fresh. The workload
links native objects without LTO; bald includes output validation. These are
instruction counts, not elapsed-time or broad application performance claims.

| Objects | Compression | bald instructions | LLD instructions | bald module bytes | LLD module bytes |
| ---: | :--- | ---: | ---: | ---: | ---: |
| 16 | Off | 969,420 | 22,295,801 | 328 | 289 |
| 128 | Off | 5,096,981 | 27,946,129 | 2,011 | 1,972 |
| 512 | Off | 19,116,004 | 47,342,414 | 7,771 | 7,732 |
| 16 | On | 1,004,024 | 22,293,035 | 268 | 229 |
| 128 | On | 5,387,121 | 27,981,160 | 1,503 | 1,464 |
| 512 | On | 20,271,756 | 47,462,796 | 6,111 | 6,072 |

At 512 objects, compression saves 1,660 bytes (21.36% of the total bald module)
for 6.05% more linker instructions. The default path uses 59.62% fewer
instructions than LLD on this workload. The 39-byte output difference comes
from retained target_features metadata.

Raw samples, toolchain versions, and the measured binary SHA-256 are recorded in
[default results](parity-foundations-instructions.json) and
[compression results](compression-instructions.json).
