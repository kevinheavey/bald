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

An isolated allocator-counting probe confirms that `std::env::args_os().next()` copies the full command line: 2,002 allocations and 98,964 bytes for 2,000 synthetic arguments, despite consuming only argv[0]. Reusing the program name already retained by Bald's response loader is being tested as a candidate. Allocation counts are mechanism evidence, not end-to-end timing improvements.

An actual ELF LLVMgold plugin link exposed a separate correctness gap: the pre-change dynamic executable and installed dynamic companion both generated an executable exiting 42; the installed static executable exited on SIGSEGV. GNU linker-plugin loading uses its own direct `dlopen` path and had bypassed the companion handoff. The recorded reproduction is `llvmgold-before.json`; the fix and post-fix verification will be recorded separately.

## GNU plugin fix and measurement calibration

The GNU plugin path now shares the dynamic-runtime requirement with the LLVM library loader. Handoff happens after a plugin is selected and before compiler-wrapper directories or resolution files are created. A lower-level check also protects direct plugin-loader callers. Non-LTO object links still stay in the static executable.

The final combined working-tree build (GNU fix plus the argument-loading candidate) passed Clippy with warnings denied, ten response-loader tests and two GNU-loader tests, all 84 corpus checks with 4,002 traced inputs, and actual GCC/LLVMgold/LLVM full/ThinLTO links in default fork and no-fork modes. Missing-companion diagnostics passed for both LLVM library and GNU plugin loading. The intermediate late-handoff implementation leaked a wrapper directory and resolution file; the early-handoff build leaves neither behind in both modes. Explicit WebAssembly routing and both argv[0] aliases produced identical output through response files. Source patch, compiler identity and copied artifact hashes are preserved; these checks do not imply a performance improvement.

A fresh A/A control on the frozen previously installed Bald used 128 blocks of 64 balanced rounds (16,384 verified timed links) with the grouped warm-CPU method. Its before/after ratio was 1.00238, 95% CI [0.99517, 1.00963], inside the existing 1% parity gate. No samples were removed. This calibrates that grouped method on this binary and session, not the original idle-cadence method or every large workload.
