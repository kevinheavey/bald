# Incremental bitcode extraction state (2026-09-12)

Shipped after the [linker comparison](linker-head-to-head.md): accept
`--no-stack-first`, and stop rescanning all selected bitcode symbols after every
archive extraction. The latter reuses `bald_archive_extract::SymbolState` with
the existing interned IDs. No new scheduler, parser, dependency, or benchmark
framework is introduced.

Selected bitcode inputs only accumulate. Cache their definition/reference
presence and process each new module once. Generated native objects can still
be retired: native/COMDAT state is rebuilt as before, and a clean LTO round
still suppresses bitcode needs until LTO becomes dirty again. Weak references
do not extract members. Wrapping and ordered member selection are unchanged.

## Measured result

Baseline is `23dff4ed`, including the CLI fix. Locked release builds, unchanged
LLVM 22 backend, CPUs 24–25, two linker/worker threads, warm input files and fresh
outputs. Instructions, elapsed time and RSS are separate runs, with alternating
arm order. Six samples per metric for captured C++; three for retirement and
native controls. Tests ran on separate CPUs during part of the first C++ screen;
the scratch disassembler build ran on separate CPUs during part of the controls.
These are bounded diagnostic screens, not a formal acceptance gate.

| Captured workload | Instructions before → after | Elapsed before → after |
|---|---:|---:|
| C++ full LTO | 8,188,268,506 → 7,994,195,468 (−2.37%) | 1370.44 → 1352.10 ms (−1.34%) |
| C++ ThinLTO | 10,744,275,066.5 → 10,540,258,779.5 (−1.90%) | 1030.45 → 1009.11 ms (−2.07%) |

Elapsed sample ranges do not overlap for either row. Phase preflights put
`wasm-lto-prepare` at 20.98 → 3.03 ms (full) and 20.99 → 3.00 ms (thin).
That phase includes archive extraction, not just the resolution map setup.
`wasm-inputs` remains about 100–101 ms. Whole-link peak RSS is effectively flat
(full 125,146 → 125,120 KiB; thin 107,020 → 107,006 KiB).

Retirement controls confirm two worker rounds in both modes. Instruction
changes are +0.059% full, −0.011% ThinLTO cold, and −0.065% ThinLTO warm;
elapsed medians are 592.48 → 594.13, 200.11 → 199.70, and 39.97 → 40.01 ms.
These small control differences are not claimed as speedups. Warm cache hashes
and modification times remain unchanged. The 12 native controls have matching
bytes and instruction changes between −0.017% and +0.020%.

## Correctness and reproduction

- All measured output hashes match within and between arms.
- 30 Rust unit tests and strict all-target Wasm clippy pass. The new unit test
  compares cached state against the previous full-scan algorithm over 40 module
  additions, including clean/dirty transitions without a new bitcode input.
- Targeted integration tests cover transitive lazy archives, start-lib, wrapping,
  memory64, partial links, forced symbols, member order, local aliases, mixed
  definition ordering, duplicate controls, internalization and empty modules.
  The internalization test initially used LLVM 18's disassembler on LLVM 22
  bitcode; it passes with the matching disassembler built from the existing SDK
  source tree. No system toolchain was changed.
- C++ full/thin and JSON wasm32/wasm64 execute successfully with the new negative
  flag and retain the earlier head-to-head output hashes. Both retirement
  fixtures execute `result() == 42`.
- Layout tests verify last-flag-wins and byte identity against default/data-first
  and positive/stack-first modes. The help text lists the negative spelling.

[Raw measurements and runtime replay](lto-extraction-state-records.tar.gz)
contain commands, binary/input hashes, phase traces, per-sample metrics and the
small scratch runtime replay using the previous comparison's helpers. Reuse
`scripts/bench-wasm-captured.py` with captures `/tmp/bald-lto-host-before/cpp`
and `/tmp/bald-lto-host-thin/cpp`, `--samples 6 --min-worker-phases 1`.
Retirement captures are `/tmp/bald-lto-sparse-retirement/{full,thin}`; use
`--samples 3 --min-worker-phases 2` and `--thin-cache cold|warm` for thin.
Use `scripts/wasm-backlog-corpus.py` on `/tmp/bald-backlog-corpus` for native
controls. All use backend
`/root/projects/bald-wasm/target/dist/bald-wasm-clean-sdk/lib/bald/wasm-lto`.

The measured candidate SHA256 is
`15bd3febcd51898ef88596df90ec0ae1b162a5909227da6cbcffe452a1fbf02b`.
Moving only the unit-test module to the end of the file for clippy yields final
binary `17038a35ab31cecf1ea3aa4511f8dbd885f3c9fe7e0fb893a8e0465d2dbf476a`.
Their extracted `.text` sections are byte-identical (SHA256
`997a5204388a9bb5cc0813fcb84aa452e70e7196bc79d51118870a8fbf465cc3`);
runtime replays also check the final build.

## Remaining bottleneck

This removes about 18 ms of avoidable extraction work, not the separate
~100 ms input/metadata cost. It does not erase the SDK LLVM 22 lead measured in
the head-to-head comparison. The next target is metadata reading for lazy
bitcode archive members: inspect the existing bounded archive pool and LLVM's
metadata APIs before changing scheduling or introducing another parser.
Full LLVM optimization still dominates total link time. No world-fastest or
complete-LTO-performance claim is warranted.
