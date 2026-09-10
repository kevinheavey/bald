# Initial wasm32 instruction counts

Measured on 2026-09-10 with the standalone release build of `bald-wasm` and
`Ubuntu LLD 18.1.3` on AMD EPYC 9454P 48-Core Processor.

Each corpus contains a live cross-object call chain and unreferenced functions.
Both outputs execute in Node and return the expected result. Five alternating
samples per linker use fresh output files and warm input caches. The metric is
whole-process `perf instructions:u`, including startup and all user threads.
All samples report 100% counter scheduling coverage. Bald includes its output
validation pass. The system was busy; no wall-clock speed claim is made.

| Objects | Bald median instructions | LLD median instructions | Bald / LLD |
|---:|---:|---:|---:|
| 16 | 829,565 | 22,291,012 | 0.037 |
| 128 | 4,387,062 | 27,952,686 | 0.157 |
| 512 | 16,468,074 | 47,343,243 | 0.348 |

The 512-object corpus uses about 65% fewer instructions with bald. This is a
small synthetic workload and the implementations have different feature coverage;
the result does not establish a general advantage over LLD. Startup overhead
dominates the smaller corpora. Bald outputs are 39 bytes larger on these corpora.

Raw samples, output sizes, compiler version, CPU, and the measured bald binary
SHA-256 are in [instructions.json](instructions.json). Reproduce with:

```sh
cargo build --release --locked -p bald-wasm
python3 scripts/bench-wasm-instructions.py --output /tmp/wasm-instructions.json
```

Validation accompanying this implementation: 23 integration tests through each
CLI (`bald-wasm` and `bald --wasm`), two binary-reader unit tests, and all 27
existing ELF core integration tests passed. Format and targeted Clippy checks
passed. The full repository test suite was not run.
