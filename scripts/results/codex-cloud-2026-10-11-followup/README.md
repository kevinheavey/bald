# Follow-up: protect existing wins, 2026-10-11

The Cargo-installed runtime implementation was committed and pushed as `59e22571` on `perf/cloud-bench-runtime`. This report extends the preceding [Cargo-install investigation](../codex-cloud-2026-10-11-cargo-install/README.md). Neither a registry release nor a reusable-environment publication has occurred.

## Full original-cadence diagnostic

The exact previously installed pair was frozen while testing all 14 prepared workloads at one and four threads against pre-change Bald, pinned Wild and pinned Mold. The fixed campaign used 32 balanced rounds per cell: **3,584 fresh-process timed links**, each with a fresh output, cache disabled and verified behavior. All completed successfully. The original 100-ms quiet-host check ran before every link; this is distinct from the earlier grouped warm-CPU confirmation. No observations were removed. The measured binary hashes are recorded in the raw data; edits prepared during this run did not alter those binaries or run compilers.

Nominal, unadjusted 95% intervals yielded 50 wins, six inconclusive comparisons and zero losses against the reference linkers. Against pre-change Bald they yielded eight wins, 20 inconclusive comparisons and zero losses. The reference comparisons still inconclusive were:

- chain-9 and chain-61, one thread, against Wild;
- chain-2000, one thread, against Mold;
- archive-25-percent, one thread, against Wild;
- archive-100-percent, one thread, against both rivals.

All four-thread reference comparisons were nominal wins. These diagnostics do **not** establish equivalence to pre-change Bald: wide intervals can conceal small regressions, and the original idle-cadence A/A controls failed the 1% parity gate. The report does not pool these samples with the warm-CPU confirmation or claim the inconclusive cells became wins. See the compressed raw JSON and log for every interval, median and sample.

Reproduction, after activating `/workspace/tooling/bald-env.sh` and retaining the prepared corpus and binaries:

```sh
python /workspace/bench-cloud/host-tuning/compare.py \
  --label cargo-installed-full-idle --rounds 32 --threads 1,4 \
  --after /workspace/bench-cloud/cargo-install-root/bin/bald \
  --cases chain-9,chain-61,chain-201,chain-2000,cpp-debug,cpp-debug-gc,cpp-release,archive-01-percent,archive-25-percent,archive-100-percent,custom-sections-12288,shared-library-400,ripgrep-debug,ripgrep-release
```

`compare.py` imports the prepared cloud `run.py` and repository benchmark helpers. Adapt all paths together on another host. Large production C++ links and additional hosts are outside this compact corpus.

## Further investigation

An isolated allocator-counting probe confirms that `std::env::args_os().next()` copies the full command line: 2,002 allocations and 98,964 bytes for 2,000 synthetic arguments, despite consuming only argv[0]. Reusing the program name already retained by Bald's response loader was tested and reverted: the 8-block, 12-round full 28-cell pilot (8,064 verified links) found every before/after comparison inconclusive. Allocation counts are mechanism evidence, not end-to-end timing improvements.

An actual ELF LLVMgold plugin link exposed a separate correctness gap: the pre-change dynamic executable and installed dynamic companion both generated an executable exiting 42; the installed static executable exited on SIGSEGV. GNU linker-plugin loading uses its own direct `dlopen` path and had bypassed the companion handoff. The recorded reproduction is `llvmgold-before.json`; the fix and post-fix verification are recorded below.

## GNU plugin fix and measurement calibration

The GNU plugin path now shares the dynamic-runtime requirement with the LLVM library loader. Handoff happens after a plugin is selected and before compiler-wrapper directories or resolution files are created. A lower-level check also protects direct plugin-loader callers. Non-LTO object links still stay in the static executable.

The final combined working-tree build (GNU fix plus the argument-loading candidate) passed Clippy with warnings denied, ten response-loader tests and two GNU-loader tests, all 84 corpus checks with 4,002 traced inputs, and actual GCC/LLVMgold/LLVM full/ThinLTO links in default fork and no-fork modes. Missing-companion diagnostics passed for both LLVM library and GNU plugin loading. The intermediate late-handoff implementation leaked a wrapper directory and resolution file; the early-handoff build leaves neither behind in both modes. Explicit WebAssembly routing and both argv[0] aliases produced identical output through response files. Source patch, compiler identity and copied artifact hashes are preserved; these checks do not imply a performance improvement.

A fresh A/A control on the frozen previously installed Bald used 128 blocks of 64 balanced rounds (16,384 verified timed links) with the grouped warm-CPU method. Its before/after ratio was 1.00238, 95% CI [0.99517, 1.00963], inside the existing 1% parity gate. No samples were removed. This calibrates that grouped method on this binary and session, not the original idle-cadence method or every large workload.

## Rejected narrow CPU detection

A fresh user-CPU profile attributes 5.71% of Bald samples to Rust's general runtime feature initialization. The earlier absolute report used all processes as its denominator; `current-perf-relative.txt` and `current-perf-comms.txt` preserve the correct Bald-only view. Glibc Intel cache probing and static PIE relocation take larger shares. CPU sample percentages are diagnostic, not wall-clock savings estimates.

Replacing Bald's AES and POPCNT queries with a cached CPUID leaf-one probe passed oracle tests against Rust feature detection, targeted unit tests, Clippy, actual plugin checks and the full corpus readiness checks. A fixed 32-block, 32-round, four-arm trial on the three small one-thread cases (12,288 verified links) nevertheless regressed against the frozen optimized Cargo-installed binary:

| Case | Baseline / candidate time | Nominal 95% interval |
|---|---:|---:|
| chain-9 | 0.94058 | [0.91725, 0.96451] |
| chain-61 | 0.93068 | [0.90188, 0.96039] |
| archive-100-percent | 0.96582 | [0.94482, 0.98729] |

Ratios below one mean the candidate takes longer. These are pilot intervals without multiplicity adjustment. The candidate was rejected and reverted, rather than shipping a regression. Its source patch, binary identities, raw timings and checks are archived here; the binary snapshots themselves remain compressed outside Git in the prepared environment.

The call graph in `features-detect-callers.txt` explains why the narrow probe cannot remove the general initialization: object parsing invokes `memchr`'s AVX2 dispatcher, which still calls Rust's runtime detector. Adding an independent probe duplicates work. Disabling AVX2 would change the large-input algorithm and is not an acceptable shortcut. Any further detector optimization must preserve AVX2 hardware and operating-system state checks, portable fallback behavior, and large-workload performance. No such replacement has been accepted in this report.

The retained source change in this follow-up is the GNU plugin correctness fix. Argument-copy and narrow-feature experiments are archived evidence, not shipping optimizations. Confirming performance on another host and on production-size C++ remains necessary before broader claims.

## Final retained build and performance limits

After reverting both experiments, the retained GNU-fix source was rebuilt and installed with one ordinary `cargo install --path crates/bald` command into a separate root. Cargo installed both executables without a release script, wrapper or caller Rust flags. The installed binaries are byte-identical to the validated target binaries. Actual GCC, LLVMgold, LLVM full/ThinLTO, fork/no-fork, missing-companion and all 84 corpus checks passed; 4,002 input identities were traced. Build and install logs, hashes and readiness evidence are archived. The corpus check initially refused to run below 20 GiB free; superseded experiment executables were preserved as lossless compressed snapshots and reclaimed, and the unchanged guard then passed. No timing was accepted below the space guard.

The fixed native comparison against the frozen earlier optimized Cargo installation used eight blocks of 16 balanced rounds across all 14 cases at one and four threads: **7,168 verified fresh links** with four-core affinity. All 28 comparisons were nominally inconclusive. This detects no statistically significant native regression but establishes neither equivalence nor a new performance win. Source changes in the retained follow-up fix GNU plugin safety and temporary-file cleanup; the rejected argument-copy and CPU-probe candidates are absent. The raw matrix keeps samples in loop order (thread width, case, block, round, arm); summary rows label the width.

Actual plugin links exposed an additional runtime tradeoff. The initial four-core diagnostic and a three-core repeat both aborted on the unchanged quota/interference guard. Their partial raw data and logs are retained as incomplete runs and are not pooled. A separate fixed diagnostic used two-core affinity to leave quota headroom, with requested linker widths of one and four threads. All three arms shared that affinity and the exact same prepared input. Six cells, 16 blocks of 16 rounds and three arms produced **4,608 verified fresh links**. Every link also left the dedicated temporary directory empty.

| Plugin | Requested threads | Original dynamic / automatic handoff | Nominal 95% interval | Original / direct companion |
|---|---:|---:|---:|---:|
| GCC | 1 | 0.95943 | [0.89745, 1.02569] | 1.02778 |
| LLVMgold | 1 | 0.85045 | [0.80630, 0.89702] | 1.00422 |
| LLVM full PE | 1 | 0.85494 | [0.81644, 0.89526] | 1.00229 |
| GCC | 4 | 0.90002 | [0.87099, 0.93002] | 1.00519 |
| LLVMgold | 4 | 0.90788 | [0.88507, 0.93128] | 0.99988 |
| LLVM full PE | 4 | 0.92609 | [0.88318, 0.97108] | 1.01727 |

The automatic handoff is nominally slower in five of six cells (roughly 8–18% additional time), with GCC at one thread inconclusive. Direct companion invocation is inconclusive against the original dynamic executable in all six cells; its complete intervals are in the raw JSON. These are unadjusted pilot intervals, small LTO fixtures and a two-core affinity diagnostic, not independent confirmation or performance qualification on the normal four-core setup. They demonstrate why a universal “wins without tradeoffs” claim is not supported. For LTO builds, direct `bald-dynamic` invocation avoids the extra primary startup while preserving the single-command installation. Automatic routing that fully avoids that startup remains unresolved.

No additional performance optimization met the acceptance bar in this follow-up. The existing native runtime optimization and GNU plugin correctness fix remain; the negative evidence is committed alongside them. Another host, production-size C++ and representative LTO workloads remain outside this compact corpus. Nothing was published to the package registry or merged into main.
