# RISC-V direct branch alignment, 2026-10-12

An odd `R_RISCV_BRANCH`, `R_RISCV_JAL`, `R_RISCV_RVC_BRANCH`, or
`R_RISCV_RVC_JUMP` displacement previously passed range validation. Encoding
silently discarded bit zero and redirected the branch to the preceding byte.
GNU ld rejects these inputs. The defect affects both RV32 and RV64, including
odd relocation addends and final consumers of relocatable partial links.

The fix checks the biased displacement with a mask that validates its range
and implicit low bit together. Valid branches keep a single validation branch.
Indirect CALL/CALL_PLT sequences retain their existing `jalr` semantics; they
may intentionally clear bit zero. Linker-script support was not changed.

The source fix is `d741f69d`; the measured integrated candidate is
`75cff19316e1226d2725519adc806eb81b6b84aa`, based on main
`6ddb12cc6582335766f7e91fbc58d9231aa87e16`. Both binaries were built with
`CARGO_NET_OFFLINE=true scripts/build-release.sh -p bald -p bald-wasm` in the
same isolated worktree and target cache. `build-identity.json` records the
revisions, changed source/test paths, and equal manifests/build recipe;
measurement and regression reports record exact executable hashes.

## Correctness

`check-regressions.py` uses an independent signed-range/evenness model and
compares GNU ld with the baseline and candidate. Its seed is 2026101207:

- 1,040 RV32/RV64 cases cover four encodings, positive/negative boundaries,
  signed addends, and relaxation enabled/disabled. The baseline silently
  misencoded 474 cases; the candidate agrees with GNU and the model throughout.
- All 478 accepted candidate images match the baseline byte for byte, with
  independently decoded displacements checked against the requested target.
- 544 GNU/Bald partial-link producer/consumer combinations retain validation
  and encode valid displacements correctly.
- 34 integration tests and 4 relocation unit tests pass. Three existing tests
  whose names contain `script` are excluded from the integration run.
- 16 cross-ELF execution/metadata cases pass on AArch64 and RISC-V under QEMU,
  covering partial links, static/PIE relocations, TLS, interposition, IFUNC,
  exceptions across DSOs, and machine selection. PPC64LE was unavailable.
- 1,152 seeded RISC-V edit/relink comparisons agree with independent cold
  links: 210 full, 93 null, and 849 patch relinks. Each test executes four edits
  in each of six cases per seed, for 48 seeds starting at 20261012.
- Clippy on the changed crate, formatting, crate-size, import, and whitespace
  checks pass.

During the search on initial main `c75e8c1d`, the full WebAssembly suite ran
212 tests (203 passed, 9 skipped), 2,800 semantic symbol-resolution cases passed,
and 937 C++ unwinding cases produced 6,559 correct images. These audits did not
reveal another significant bug. They precede the RISC-V fix and are recorded
separately in `validation.json`. Timed fuzz campaigns reproduce a deterministic
seeded sequence; the completed case count depends on the host and duration.

`validation.tar.gz` retains build/check logs with hashes in `validation.json`.
`regressions.json.gz` retains every differential and partial-link result.
`inputs-and-profiles.tar.gz` retains generated sources/objects and all 72
Callgrind profiles. The archive excludes executables and caches.

## Performance

`measure.py` validates 12 workloads with byte-identical baseline/candidate
outputs and QEMU execution before measuring. Each architecture has a tiny
mixed-branch input, 32,768 relocations of each branch encoding, and 16,384
relaxable calls. Every profile is a whole-process link with the cache disabled,
fresh output, no fork, one worker, and CPU affinity 0. There are three profiles
per arm per workload. Timings use 3,000 fixed, balanced AB/BA pairs per cell,
with warm inputs and the same full-link conditions. Raw samples and pair orders
are retained rather than stopped when a result looks favorable.

The latency gate tests a 1% noninferiority margin with Holm correction across
all cells at suite alpha .025. A separate fixed 4,000-pair confirmation at
alpha .025 is reserved for inconclusive cells, without pooling or early
stopping. Results describe this Linux x86-64 host and corpus; they do not prove
zero overhead on every host or workload.

All 12 cells clear the 1% gate; no confirmation campaign was needed. Valid
outputs are byte-identical. The total is 36,000 pairs (72,000 native links),
plus untimed warmups and 72 profiles. Estimated changes within fractions of
a percent should not be read as a portable speedup.

| Workload | Latency delta | 95% paired interval | Instructions delta |
| --- | ---: | ---: | ---: |
| riscv32-tiny | +0.017% | -0.076% to +0.109% | +0.000000% |
| riscv32-branch | -0.081% | -0.147% to -0.015% | +0.000000% |
| riscv32-jal | +0.022% | -0.044% to +0.089% | +0.000000% |
| riscv32-cb | -0.020% | -0.090% to +0.050% | +0.000000% |
| riscv32-cj | -0.056% | -0.118% to +0.007% | -0.000373% |
| riscv32-calls | -0.249% | -0.312% to -0.187% | +0.000000% |
| riscv64-tiny | -0.768% | -0.887% to -0.649% | +0.000000% |
| riscv64-branch | -0.314% | -0.382% to -0.246% | +0.000000% |
| riscv64-jal | -0.355% | -0.423% to -0.287% | +0.000000% |
| riscv64-cb | -0.098% | -0.164% to -0.031% | +0.000000% |
| riscv64-cj | -0.084% | -0.151% to -0.017% | +0.000000% |
| riscv64-calls | -0.116% | -0.178% to -0.053% | -0.000008% |

## Reproduction

With matched canonical release directories containing `bald` and its
`bald-dynamic` companion:

```sh
python3 scripts/results/riscv-branch-alignment-2026-10-12/check-regressions.py \
  /path/base/bald /path/cand/bald --work-dir /tmp/riscv-regressions \
  --output /tmp/riscv-regressions.json
python3 scripts/results/riscv-branch-alignment-2026-10-12/measure.py \
  /path/base /path/cand --work-dir /tmp/riscv-perf \
  --output /tmp/riscv-measurements.json --phase profile
python3 scripts/results/riscv-branch-alignment-2026-10-12/measure.py \
  /path/base /path/cand --work-dir /tmp/riscv-perf \
  --output /tmp/riscv-measurements.json --phase timing
BALD_CACHE=0 python3 scripts/test-wasm.py target/release/bald-wasm
python3 scripts/fuzz-resolution-semantic.py 180 2026101205 --bald target/release/bald
python3 scripts/fuzz-unwind-semantic.py 180 2026101206 --bald target/release/bald
python3 scripts/difftest-cross.py --target all --bald target/release/bald
python3 scripts/test-riscv-relink.py target/release/bald --seeds 48 \
  --first-seed 20261012 --cases 6
cargo test -p bald --test riscv64 -- --skip script
cargo test -p bald-output-apply-riscv64
```
