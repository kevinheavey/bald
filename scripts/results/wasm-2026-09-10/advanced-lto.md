# Advanced WebAssembly LTO — 2026-09-10

This change builds on the resolution worker introduced in `262b665f`. LLVM performs
IR optimization and code generation; bald still selects inputs, resolves symbols
and writes the final WebAssembly output using its existing linker.

## Changes

- Automatic discovery searches versioned and unversioned workers beside libLTO,
  its sibling `bin`, the executable, and on PATH, skipping incompatible candidates.
  Explicit path/environment overrides remain strict and select the worker even
  without another advanced flag. Discovery is cached within a link.
- The installer defaults to the selected SDK's compiler, supports versioned
  installation, and replaces an existing worker only after successful compilation
  and protocol/version validation.
- Mixed native/IR definitions use strength and original input order. Native
  resolution is recomputed when generated objects are retired for another LTO
  round; later native archive references can trigger regeneration.
- LLVM visibility now preserves native references, exports, wrapping and partial
  links while allowing unused IR definitions to be internalized. Undefined symbol
  occurrences cannot be marked prevailing, including module-assembly occurrences.

## Validation

The 144-test integration suite passed for standalone `bald-wasm` and unified
`bald --wasm`; the unified run forced the LLVM worker for all LTO inputs. The final
18-test LTO subset also passed with the worker forced on. New fixtures cover mixed
weak/strong definitions in both input orders, worker discovery and failed install
preservation, saved optimized IR, constructors/named exports, empty modules,
shared memory32/memory64 output, and partial linking with full and ThinLTO.
Mixed-definition and distributed-index tests also passed against the pinned
LLVM 22 reference using LLVM 18-generated bitcode. Formatting and clippy passed.

Worker build/backend testing uses LLVM 18.1.3. This does not establish support for
every LLVM development SDK or every application; a matching worker remains required
for advanced controls. Existing SDK application acceptance results are recorded
in the earlier parity report and were not rerun for this change.

## Instruction baseline

64 wasm32 bitcode modules, three alternating samples per linker, optimization and
code-generation level 2, two backend threads, one regular-LTO partition, fresh
outputs and no persistent ThinLTO cache. `perf instructions:u` includes processes
and descendant threads, including worker version checks and compilation. All
counters ran 100% of the measured interval; both outputs returned the expected
result in Node. These are instruction counts, not elapsed-time claims.

| Mode | Bald median | LLD 18 median | Bald / LLD | Output bytes, bald / LLD |
| --- | ---: | ---: | ---: | ---: |
| full | 219,267,849 | 138,517,658 | 1.583× | 57 / 64 |
| thin | 1,137,606,760 | 1,055,747,200 | 1.078× | 146 / 153 |

The worker path uses more instructions than LLD on this fixture: about 58% for
full LTO and 8% for ThinLTO. This establishes a baseline for further optimization;
the non-LTO advantage in earlier reports cannot be applied to advanced LTO.

Raw samples, binary hashes, tool versions and flags:
[full LTO](advanced-lto-full.json), [ThinLTO](advanced-lto-thin.json).

```sh
cargo build --release -j 2 -p bald-wasm
python3 scripts/build-lto-worker.py --install-dir target/release
RAYON_NUM_THREADS=2 python3 scripts/bench-wasm-instructions.py \
  --lto full --lto-worker target/release/bald-lto-worker-18 \
  --objects 64 --samples 3 --output /tmp/advanced-lto-full.json
# Repeat with --lto thin and a separate output path.
```
