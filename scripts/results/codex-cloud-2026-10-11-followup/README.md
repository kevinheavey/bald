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
