# Translating Bald on x86-64 Linux

This is the working checklist for the research branch. [The audit](rattle-audit.md) records earlier measurements and the [translator guide](../scripts/rattle/translator/README.md) gives reproduction commands. A test of a hand-selected client only covers that client. A successful front-end run still needs a build, behavior checks and performance measurements. Any foreign operation used by a proof must stay visible for review. The [integration experiments](rattle-integration.md) separate automatic translations, reviewed native implementations and unproved runtime experiments. The baseline is the original Cargo source for the same revision, target and features.

The automatic target is Rattle's Rust dialect. Native Rattle support modules, external calls and mixed-language links are counted separately. A whole-program native Rattle rewrite remains a research question. The [language comparison](rattle-feasibility.md#what-does-native-rattle-buy) covers which guarantees can also be expressed with the dialect.

The [31 December release survey](rattle-integration.md#release-survey-with-raw-descriptor-transfer) passed Rattle's MIR check for **392 of 1,556 selected packages**. These include 350 workspace packages and 42 external dependencies. The only new pass was `bald-subprocess`. Twelve packages failed directly, dependencies blocked 1,151, and one package supplied partial C bindings.

## 1. Method selection

- [x] Identify final-method conflicts by the resolved standard trait and method.
- [x] Preserve optimized bodies and direct, qualified and generic calls across libraries.
- [x] Exercise allocation reuse, nested iterators, early termination, reverse order, formatting errors and same-name methods on unrelated types.
- [x] Refuse unsupported dispatch and prove the controls detect fallback to a default.
- [x] Run the original override client through ordinary package generation and comparison.

The [writer test](../scripts/rattle/translator/src/forward/tests/references.rs) distinguishes an override on a type from one on its shared reference. This removed a generation failure in `tempfile`. Its `rustix` dependency still needs inline assembly support.

## 2. Either

- [x] Translate shared and mutable text views, including compile-time propagation and string validity.
- [x] Preserve structurally pinned projections and borrowed iterator signatures.
- [x] Run the Cargo-selected dependency, its tests and a downstream client. Measure optimized operations.

## 3. Crossbeam

- [x] Preserve Unix thread extensions or establish when a specific closed application needs none.
- [x] Resolve initialized static storage and validate lock-free atomic operations and memory ordering.
- [ ] Build synchronization and reclamation code, exercise epoch and deque behavior, stress concurrent readers and destruction and check verdicts.

The release projection and dispatch instruction checks pass. Epoch reclamation and the restricted two-word queue passed the runtime controls on 64-bit indices. A reduced counter reproduced seven stale and seven mixed jobs in 168 forced schedules. The [reuse experiment](rattle-integration.md#slot-reuse-and-wraparound) explains the scope. The automatic translation covers the observed two-word job layout. General-purpose deque payloads, race freedom and proof obligations remain open.

## 4. Native interoperability

- [ ] Account for the ABI of structured inputs, output ownership, native errors and callbacks.
- [x] Generate build dependencies and detect changes to implementations, contracts or assumed symbols.
- [x] Extract the native declarations used by selected GNU clients. Check register and stack arguments, named C record layouts, weak symbols and thread-local errors.
- [x] Check the [public Linux wrappers](rattle-integration.md#public-linux-calls-and-libc) and count direct Cargo dependencies independently of translation order. Verify error conventions, descriptor flags, signal restrictions and the randomness path on Linux x86-64.
- [x] Generate distinct fixed signatures for calls to one variadic C symbol. Check both against the original library and test builds. Detect changed symbols, operands and caller packages.
- [x] Generate thin C interfaces and Rust caller copies for eight functions in three real linker libraries. Check the signatures, outputs and actual calls.

The [Linux record audit](rattle-integration.md#linux-records-and-c-unions) matched 847 layout values, 65,536 records, five partially initialized signals, callback formatting and six optimized memory operations on the full `linux-raw-sys` release translation. The 13 primitive assertions passed in isolation. The full verdict failed. Foreign calls passing these types by value remain blocked.

The [scatter and gather client](rattle-integration.md#scatter-and-gather-io) matched Rust and a 45-byte expected file twice. Its checked imports include nested records, private fields, fixed integer arrays, multiple pointer levels and pointers to returned records. The executable still trusts the system calls. The release `nix` inventory has 60 unresolved binding entries.

The [Linux syscall check](rattle-integration.md#direct-linux-system-calls) passed MIR for all three packages in the `rustix` release probe. Two Rust controls and generated Rattle agreed on 14 direct syscall wrappers. A separate client matched the library's public behavior on two pinned CPUs except for how the runtimes terminate after a panic. The syscall client still has 14 foreign-call diagnostics. The public client's strict check is blocked in `linux-raw-sys`. The checked process helper imports Rust's `Child::id`.

The [native compression comparison](rattle-integration.md#native-compression-archives) passed MIR for both binding libraries and the `libdeflater` and `zstd-safe` wrappers. It checked 89 import signatures against C debug information. Original Rust, generated Rust and unproved Rattle callers agreed on all 1,152 streams twice and on 54 inputs through three extracted Bald functions. The original C archives still need contracts. The `zstd-safe` tests retain an upstream missing function under Bald's features. All seven passed twice on each Rust tree with a separate dictionary-builder feature.

The [GNU pointer and system call experiments](rattle-integration.md#gnu-system-calls-and-opaque-pointers) passed MIR for both libraries in the `getrandom` release graph plus the separate declaration unit. Two clients compared 17 poll and futex calls and 38 public API calls per run. Eight library foreign calls need contracts. The upstream fallback test switch exercised readiness polling, file ownership, wakeup and all 36 reads. Error injection and concurrent first use remain open.

The [GNU library experiments](rattle-integration.md#calling-the-gnu-c-library) translated complete release builds of Bald's byte search, build ID reader and plugin ABI through MIR. The calls still need contracts. The byte search goes through GNU `memchr`, the ID reader checks `Elf64_Phdr` and the formatter passes eight native words to `snprintf`. Taking an imported function's address remains unsupported because Rattle uses an adapter.

The dynamic, joined and instrumented builds work with these eight functions. Their foreign assumptions and the lack of an end-to-end verdict still matter.

## 5. Memory management

- [x] Exercise the full mapped-file lifecycle including remapping, protection, advice and release.
- [x] Translate non-null slice pointers, prove the helper's contracts and check the production arena growth and shrinkage methods in isolation.
- [x] Translate the complete `memmap2` release library through MIR. Check the four-argument remap, failed calls, thread-local error numbers and file contents. Exercise Bald's reservation owner separately.
- [x] Exercise both forms of `mremap` in the same executable. Check the contents and lifetime of [Bald’s file aliases](rattle-integration.md#fixed-address-file-aliases), the syscall arguments, cleanup and five injected failure sites.
- [x] Check [generic layout queries](rattle-integration.md#generic-layout-queries) with the compiler and compare a Rattle client that observes capacity changes and destructor calls.
- [x] Exercise [allocator-backed slices](rattle-integration.md#allocator-backed-slice-ownership) and an SSE2 hash table together. Check overflow, allocation failure, the leaked slice, alignment and exact release and destructor counts.
- [x] Preserve [the selected allocator archive and its startup hooks](rattle-integration.md#allocator-overrides-at-startup), verify the retained pointer in the native image and exercise allocation and freeing across APIs.
- [x] Retain both [volatile page writes](rattle-integration.md#compiler-checks-on-the-page-loops-and-cyclic-ownership). Check the archive and linked instructions and compare anonymous page residency, sparse file ranges, cancellation and reuse with one and four workers.
- [ ] Integrate arena and custom allocation with the linker. Check failures, syscall traces, allocation counts and peak memory.

The [remap experiment](rattle-integration.md#resizing-mappings) exercises native syscalls in generated Rattle code. The library and helper have ten unsafe foreign calls without contracts. The Rattle test target also needs `tempfile`.

The [arena comparison](rattle-integration.md#arena-slice-pointers) matched Rust's cursor, zeroing, contents and refusal behavior. Successful growth took 5–6% more CPU time in the two runs. The wider client still has six proof diagnostics.

The mapping client exercised real Bald allocation and remapping. The native path ignores a failed header protection call. A separately compiled research fix passed the injected failure checks. The complete linker still needs measurement.

The [System bridge](rattle-integration.md#the-system-allocator-boundary) passed 272 layouts and 51 failure paths with Rust and Rattle callers. The four foreign calls need contracts. Global installation, implicit method defaults and Bald's complete custom allocator remain open.

## 6. Parallel execution

- [ ] Preserve the customized scheduler, worker-local state, scopes, work stealing, iterators, wakeup and shutdown.
- [x] Check [shared callback storage](rattle-integration.md#shared-callbacks-in-the-thread-reservoir) and exercise the reservoir's serial, concurrent and worker handoff paths.
- [ ] Preserve same-process panic propagation. The stock Rattle runtime terminates the process inside `catch_unwind`.
- [ ] Exercise nested workloads and scaling across worker counts with and without instrumentation.

The [automatic queue translation](rattle-integration.md#crossbeam-in-the-release-linker) ran the original worker test twice in a selected `bald-wasm` closure. Rust and Rattle each executed and dropped 4,096 jobs at each worker count. The two unsafe foreign calls block proof checking. This reproduces the source's volatile slot operations and leaves its race concern open.

The [automatic iterator passes](rattle-integration.md#parallel-iterators) generated all seven libraries under `bald-par`. Tests exercise predicate inference, custom cloning, allocation reuse, owned collection and client-specific window widths. In a focused `bald-wasm` release build, all seven passed MIR. The unproved automatic translation matched the Rust workload twice at 1, 2 and 4 workers on 65,536 elements. The earlier seven-file patch experiment is separate.

## 7. Optimized code

- [ ] Account for intrinsic use, target features, runtime dispatch, vector widths and instruction selection.
- [ ] Preserve optimized byte search, NUL scans, CRC, hashing and memory operations. Record observed costs of standard library translations. Investigate changes to deliberately optimized paths separately.

The combined linkers retain the native optimized routines. Release checks cover the selected feature inventory and instruction sites. Calling across an ABI for each short name was too expensive in the initial microbenchmark. Test complete loops and links before accepting a migration boundary.

The [prefetch audit](rattle-integration.md#prefetch-instructions) checked the actual linker helper and a hand-proved Rattle assembly function. The proof also succeeded after removal of the hint. The machine check caught that loss. With the hint present the extra call cost too much to enable the rewrite. The strict build used 1.57–2.85× the CPU time across two working sets.

The [SIMD helper](rattle-integration.md#vector-operations-and-instruction-width) implements 57 standard x86-64 operations. The two packed accumulation paths retained full-width multiplication and matched Rust for all shift and shuffle controls in a separate client. Actual `hashbrown` control groups and full-width mask loops passed runtime comparisons. The standalone 256-bit byte mask split into two halves. Automatic generation reports this for review. The linker digest still requires unsupported VAES operations.

The [floating-point formatter](rattle-integration.md#floating-point-formatting) passed MIR with 27 resolved SSE2 calls and matched all 111,616 inputs twice. Its library and test proofs remain open. The SIMD library theorem passed and the separate word client matched Rust across every eight-bit shift count. The generated high-half multiply uses widened vector products.

The [full byte-search library](rattle-integration.md#automated-byte-search) passed MIR. Runtime comparisons covered 98,355 cases twice, including Bald's COFF export parser. QEMU traces confirmed the vector width of seven searches on each feature path. The COFF lookup took 2.63–2.68× as much CPU time, and one three-byte search took 3.91–3.96×. The 68 library proof diagnostics, one foreign assumption and 13 test macro errors remain open.

The [hash and cache checks](rattle-integration.md#hashing-and-cache-checks) passed MIR for both full release libraries. The hash client matched 2,053 cases and the unchanged Bald consumer matched 782 rows plus its four ordinary integration tests. Both optimized paths ran. The wrapper-only Rust control had identical executable bytes. The Rattle 64 KiB streaming case used 3.22–3.49× as much CPU as Cargo and stored the accumulator on each stripe. The dependency and detector still have 33 proof diagnostics.

The [two-library multi-pattern search check](rattle-integration.md#multi-pattern-search) passed MIR. Both optimized programs agreed with an independent reference on 28,512 results twice, including forced packed search variants. The isolated shared-borrow rewrite passed a strict comparison. The application still needs a translated symbol matcher and the processor helper still has two foreign calls to justify.

## 8. Language and build support

- [ ] Check actual unsupported generic, macro, pointer, representation, error and unwinding cases.
- [ ] Resolve Cargo units, build outputs, host tools, native linkage, LTO, tests and reproducibility on a clean generation.

The [build experiments](rattle-integration.md#cargo-inputs-and-unsafe-conversions) cover shared test helpers, procedural derives, build output capture, conditional byte order and unsized ownership. A ragged table passed a strict comparison with slice-valued indexing. The ELF, COFF and Mach-O application projections reached MIR and their unproved clients matched Rust. The public dependency has a larger API and still blocks a standalone build. The Mach-O bulk scan lost vectorization and took more CPU time.

The translator now reports the source language of each staged library root, nested Rattle modules and separate support packages. The initialized-slice pass brought the release decimal formatter through MIR. The actual PE section key appender and decimal boundary checks matched 65,556 reference rows twice. Ten Rattle proof diagnostics remain for that library.

The [positive width check](rattle-const-generics.md#positive-record-widths) keeps the snapshot reader's zero-width rejection at compile time. The three-crate example passed a strict verdict. The PE subset preserved its generic forwarding and all ten Rust codec tests. Arbitrary future widths still require the original standalone API.

A [strict comparison](rattle-integration.md#associated-type-defaults) passed for default and explicit associated type arguments in separate crates. The [complete `gimli` reader](rattle-integration.md#recursive-record-storage-and-dwarf) with the selected release features passed stock Rattle MIR. All 299 upstream tests passed with Rust before and after the translation. A separate unproved Rattle client matched Rust on unwinding, storage recovery and expression decoding. The strict build is missing the test dependency `test_assembler`.

The [path comparison](rattle-integration.md#paths-under-a-linker-root) obtained strict client verdicts for the prefix decoder and the release `bald-chroot` library. It matched the Rust reference on 105,598 prefix inputs and 484,404 Linux resolutions. A strict build of the script reader and both dependencies matched the two Rust controls twice on 64,513 inputs, including allocation and borrowed-view checks.

The [YAML comparison](rattle-integration.md#yaml-token-ownership) passed MIR for the complete three-library release graph. The original Rust, generated Rust control and Rattle programs matched all 484 LLVM walks twice. Strict checking still stops in the byte-search dependency and its CPU helper.

The full release probe reproduced its generation and diagnostics twice with empty Cargo targets. It still has blockers. The [compression comparison](rattle-integration.md#compression-buffers-and-block-decoding) exercised the automatically translated release dependency. All three builds matched on 1,065 cases, including 505 expected failures. The separate support library has two unanswered proof goals. The checksum call and complete parallel decoder remain outside that control.

The [Zstd comparison](rattle-integration.md#zstd-frames-and-test-inputs) passed MIR on both release libraries and matched all 1,103 cases twice on the original Rust, translated Rust and Rattle builds. Exact 256 KiB frames took 1.06–1.08× Cargo's CPU time. The full Rattle build has 16 unanswered library goals, six unresolved test uses of `zstd` and the 33 existing hash and detector diagnostics. Both Rust trees passed all 62 upstream debug tests twice and reproduced the same release-only panic expectation failure.

The [error comparison](rattle-integration.md#error-ownership-and-context) kept both Rust-dialect roots, preserved one-word owners and passed all four original tests in a separate unproved run. The callback and raw-view modules still needed native ownership bounds in the measured implementation. Both dialects proved the [SIMD support library](rattle-integration.md#does-simd-require-native-rattle).

The [build script comparison](rattle-integration.md#generated-files-and-module-names) generated the private module in `serde_core` and passed module names to Rattle. Six unsized and trait-object declarations still fail its interface check.

Two [clean standalone runs](rattle-integration.md#standalone-release-survey-on-29-december-2026) agreed on 320 generated packages, seven support libraries and 175 MIR passes among 1,556 selected packages. They also reproduced the same blockers. This is a different experiment from projecting the closed linker application below. The counts overlap.

The [release application survey](rattle-integration.md#application-survey-on-30-december-2026) `run-NIlUR2` generated 336 of 1,556 selected packages. All 317 previous MIR passes held. Eight additions brought the total to 289 workspace packages and 36 dependencies. The survey counted the `libc` interface separately. [Five application clients](rattle-integration.md#error-handling-arguments-and-borrowed-lookups) and [three more libraries](rattle-integration.md#initialized-views-callbacks-and-mutable-jobs) matched Rust twice in unproved executables. The checks cover typed errors, metadata diagnostics, native arguments, input selection, debug strings, ELF CREL, AArch64 relocations and Mach-O string tables.

In the same survey, the [parallel client comparison](rattle-integration.md#bucket-sort-and-elf-replacement) matched Rust with one, two and four workers for both sorting and ELF replacement. The same survey passed all 96 isolated request cases in the separate runtime build.

The [input search comparison](rattle-integration.md#input-search) matched all 162 callback visits in 54 searches and passed the isolated strict check. It exercises private unsized specialization and borrowed OS string collection together.

The repeat release survey `run-zM78TO` retained all 325 MIR passes. Its partial `libc` bindings now cover the selected calls from `nix` and the forwarded call from `bald-process-lifetime`. Generation of `nix` then stopped at a C pointer conversion. The later path and callback work is outside this count.

Release survey `run-nDpL50` passed MIR for 294 workspace packages and 37 dependencies. It retained the previous 325 and added `nix` plus five workspace packages. A partial `libc` interface passed separately. The [survey breakdown](rattle-integration.md#release-survey-with-the-linux-system-bindings) records what was generated and what remained blocked.

The [Mach-O text-stub parser](rattle-integration.md#mach-o-text-stubs-and-json) and its eight locked dependencies passed MIR without hand edits. The native JSON checks, three successful parser calls and four exact diagnostics matched the original Rust executable. This separate library build has its own feature selection and adds no packages to the release survey count.

The [thread reservoir and JSON survey](rattle-integration.md#release-survey-with-the-thread-reservoir-and-json-parser) `run-04mSYz` passed 346 of 1,556 packages through MIR. It retained all 331 previous passes, with 305 workspace libraries and 41 dependencies passing in total. The partial C declarations remain outside the count. The [Linux API comparison](rattle-integration.md#public-linux-calls-and-libc) measured the difference between raw negative Linux errors and the C library's `errno` convention.

The [execution and file lease survey](rattle-integration.md#release-survey-with-execution-and-file-leases) `run-EJhS2w` retained the 346 passes and added 17, bringing the total to 363 of 1,556. The 321 workspace and 42 dependency passes exclude the partial C binding library. The [file lease comparison](rattle-integration.md#file-leases) ran the generated package and checked the Linux calls against the Cargo release.

## 9. Linker

- [x] [Compare clients](rattle-integration.md#using-a-completed-survey-for-a-client) whose entire dependency graph passed MIR while retaining the failed survey status.
- [x] Compare the [SDK tool lookup](rattle-integration.md#sdk-tool-lookup) with Rust twice on six Linux cases. The generated client checks retry selection, argument forwarding, both output streams and typed errors. Native Windows execution remains untested.
- [x] Check [isolated requests](rattle-integration.md#isolated-process-requests) with Rust and Rattle senders and receivers. All 96 combinations and repeats matched. The process adapter uses Rust's process implementation and the runtime check uses an unproved build.
- [x] Compare [output publication and cleanup](rattle-integration.md#ordinary-rename-publication-and-signal-handling) on Linux. Check ordinary rename, exchange failure, rollback, bounded cleanup, redelivery of pending signals and a file-backed fault in a separate process.
- [x] Compare [subprocess completion and descriptor cleanup](rattle-integration.md#release-survey-with-raw-descriptor-transfer) against Rust, including the failure to open `/dev/null`, signal status and release of executable pages.
- [ ] Translate [bald-input-types and all its release dependencies](rattle-integration.md#release-dependencies-of-bald-input-types). Report remaining partial bindings separately.
- [ ] Join input loading, archive partitioning, parsing, resolution, layout, relocation and output generation.
- [ ] Exercise compression, LTO, CLI and diagnostics, integration tests and representative complete links.
- [ ] Compare outputs, execution, wall time, CPU, peak memory, allocations, scaling and assurance guarantees.

Two mixed-linker experiments reach complete links. One replaces RELR encoding. The other uses eight generated exports for name hashing and section policy. Each compared 1,133 cases on five builds. Both recorded 1,058 actual linker invocations by case and the same hidden-PIE failure as unmodified Rust. Instrumentation witnessed the translated operations in 27 and 1,041 cases respectively. The [timings and regression checks](rattle-integration.md#linking-real-programs) cover these boundaries. Most linker code still runs in Rust. None of these measurements establishes performance or verification of a whole Rattle linker.

The [output staging and Unix jobserver survey](rattle-integration.md#release-survey-with-output-staging-and-the-unix-jobserver) `run-kvTCUZ` reached 381 MIR passes (339 workspace and 42 external). It retained all previous passes, added 18 and counted the partial C interface separately. The audit records the remaining blockers, the CPU quota difference and the limits of the mixed AVX-512F check.

The [page worker survey](rattle-integration.md#release-survey-with-the-page-workers) `run-MnuQDG` retained those 381 passes and added ten workspace packages. That brought the total to 391 of 1,556 (349 workspace and 42 external). The generated C interface remains separate. Thirteen packages failed directly and 1,151 were blocked by dependencies.

The [C stream survey](rattle-integration.md#release-survey-with-the-c-stream-bindings) `run-M7yrMg` kept all 391 passes and generated one additional library. The [direct import check](rattle-integration.md#which-calls-still-use-libc) covered all 43 workspace packages with a Cargo edge to `libc`. It identified 25 C functions in the original Linux release builds. The new library, `bald-subprocess`, failed its interface check where Rust accepts raw descriptor numbers.

## Findings

The initial six Either conflicts were the first errors in their respective impls. Iterating a diagnostic probe on a throwaway copy exposed 24 conflicting methods in the selected feature set. They span Clone, fmt::Write, two Iterator and two DoubleEndedIterator impls. The next diagnostics concerned pinned field projections and four signatures with higher-ranked bounds. The [subsequent automatic build](rattle-audit.md#either-on-28-december-2026) passed for the Cargo-selected library and test configuration. The comparison stops on missed concrete overrides. Unsupported inputs include adapter internals calling a moved override, opaque bounds that cannot express the companion and unrestricted mutable string slices. The measurements include a 2.82× CPU cost for the tested fold and a 2.56× cost in the direct control.
