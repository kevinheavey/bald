# Rattle translator audit and completion backlog

**Regression status.** The translator now declines the four inputs below before publication. The selected Cargo checks in B2 now have regression coverage. B3 now covers the finite private RELR instantiations. B4 through B6 cover pointer conversions, the application-specific Rust check and differential execution. The selected Crossbeam subset passes Rattle interface and MIR generation. The [new release projection](rattle-integration.md) also translates private initialized function storage. The strict Bazel proofs remain blocked. See [atomic dispatch](#c3-atomic-dispatch) and [client checks](#c4-client-initialization-and-proofs). The earlier Bald measurements still describe the inputs tested. None of the four counterexamples establishes a failure in a production Bald input.

This audit covers the working tree on `research/rattle-feasibility` based on Bald `72d252146d`, Rattle `3237c1496`, Rust 1.100.0 and x86-64 Linux. The translator is uncommitted, so the Bald revision alone cannot reproduce the tool. The [feasibility notes](rattle-feasibility.md) and [const-generic measurements](rattle-const-generics.md) contain historical results. Use this file to track unfinished work.

## Pair imports and direct method forwarding

The [pair generator](../scripts/rattle/translator/src/bridge/pairs.rs) now handles the output adaptation previously embedded in the discard audit. It checks the producer and consumer types, identifies the actual standard iterator operations with rustc and emits both modules for review. A second example compiles and executes the generated Rust for u32 pairs, checking element order, empty input and an odd trailing word. A same-named custom collect method is rejected. The discard rerun matched the 12 mappings and 21 chunks below with the same four reviewed imports. Selecting the source module, managing the mappings and checking the native ABI remain manual.

## Either on 28 December 2026

[Commands and limits](../scripts/rattle/translator/README.md#final-methods-and-mutable-text). The Cargo-selected Either 1.18 library now builds from the full selected source. The two older Python experiments invoke ordinary comparisons. Compiler-directed dispatch and native field projections replaced their source selection. The initial six conflicts were the first errors reported in each impl. The actual totals are 24 methods in the library and one more in its test configuration. Rattle accepted the 14 generated iterator proof goals without new axioms. The weak standard step relation limits what they establish.

The upstream harness matched eight executed tests by name. The text client matched 60 lines, the original override client 22, and the expanded client 100. The expanded client checked 49 concrete instances covering 24 methods. It includes short-circuit remainder checks, nested iterators, both forms of borrowed iteration and pin projection, and a formatter that writes part of its output then fails. A separate counter test checks which implementation ran even when the value is identical. The translator rejects a hidden default in a standard iterator adapter and one in tuple Extend on IterEither. Unsupported concrete instantiations can therefore still block a downstream application. These results supersede the selected-client Either notes below.

The [performance client](../scripts/rattle/translator/audit/either/perf.rs) also matched all five checksums or outputs. CPU and elapsed samples below are milliseconds per process including startup. The script checks the comparison and Cargo dependency, pins one CPU, discards a warm-up and alternates launch order in 12 pairs. The ratios are medians of paired CPU times. Rattle used O3 and the Cargo reference used release dependencies and a ThinLTO driver.

| Case | Rust CPU | Rattle CPU | CPU ratio | Rust elapsed | Rattle elapsed |
|---|---:|---:|---:|---:|---:|
| Direct range fold | 61.74 | 157.27 | 2.56 | 62.53 | 157.94 |
| Either range fold | 57.79 | 163.99 | 2.82 | 58.25 | 164.59 |
| Early position | 126.89 | 162.91 | 1.30 | 127.32 | 164.14 |
| Repeated same-variant clone | 48.23 | 30.02 | 0.63 | 49.76 | 30.50 |
| Formatting into reused storage | 43.50 | 24.69 | 0.56 | 43.93 | 25.04 |

In the measured Rattle binary the forward inner loops in the first two cases have 108 identical bytes, and the reverse loops have 89 identical bytes. They unroll four dependent shift/add operations with no method call in the loop. Rust's forward main loop combines eight operations using a multiplication and induction variables. Translation preserved the branches and specialized traversal. Performance parity of the compilers is still open. These loop timings do not predict whole-link latency.

## Input page discard and interoperability on 28 December 2026

[Reproduction and scope](../scripts/rattle/translator/README.md#generating-native-imports). The translator now generates the Rattle side of a reviewed Rust import surface from a shim. Both mapping experiments use the generator. The host library, C ABI adapter and trusted symbol lists remain explicit. The default translator suite passed 67 tests and skipped 16 explicitly ignored cases. Formatting checks and Clippy with warnings denied passed. The separate arena rerun checked 21 arenas covering 42 MiB and rejected both mutation and destruction while retaining a view.

**File mappings.** The [page-discard client](../scripts/rattle/translator/audit/discard/main.rt) ran with 12 sparse, read-only mappings in three batches. The totals were 256 MiB minus one byte, exactly 256 MiB and 320 MiB plus 77 bytes. Rattle saw the original addresses. It ran Bald’s sort, merge, alignment and 32 MiB splitting code. The final collection emits scalar words directly because a Rust import cannot accept a slice of tuples. The test compares the entire plan to Rust's `InputPages::from_shards` and checks the borrowed slice before invoking Bald's existing discard method against it. A truncated pair and a changed address were rejected. All 21 planned chunks matched successful `MADV_DONTNEED` calls by address, size and multiplicity. The client checked the file endpoints after refaulting. The arena test also passed with generated imports, including both negative lifetime checks.

The [native host](../scripts/rattle/translator/audit/discard/host.rs) still creates the files, owns the mappings and runs the private Rayon pool, Crossbeam and libc. The test includes an independent Rust plan, address logging and syscall tracing. It establishes no timing result. It tests one component of input teardown, not a complete translated loader. The four trusted operations are open, file borrow, submit and drop. No generic libc binding or unreviewed foreign assumption has been added.

**Either.** The release inventory (`run-TuSoUg`) recorded Left, Right, as_ref, as_mut and either for Rayon, and the two variants for bald-dso-definitions. The selected client exercised these methods, the two generic text propagation checks, UTF-8 including embedded NULs and repeated in-place ASCII mutations. Both variants retained their allocation addresses during case conversion. All 60 output lines matched the full native Either crate. The safe mutable view only covers String-backed borrows. There is no general mutable substring implementation. Temporarily isolating the unsized failure exposed six additional final-method conflicts in clone_from, write_fmt and two pairs of fold and rfold overrides. Normal translation retains those implementations and reports the unsupported crate.

**Crossbeam and libc.** The release inventory lists backoff operations in Rayon core, the pool and deque, atomic consume in epoch and lock-free dispatch in bald-input-name. No direct Unix handle extension use appeared in these references. This does not justify removing the extension from the public library. The earlier closed-application checks remain separate. bald-input-page-discard directly references libc's madvise and MADV_DONTNEED. Other input components also need mapping, remapping, protection, file type checks and randomness. The tested bridge keeps those dependencies native.

## Automatic selection and native boundaries on 28 December 2026

The six package-specific rewrite switches have been removed. The translator discovers candidate moves across packages, checks Rust 2015 root paths, and uses rustc records to detect joins, union moves, callback tables and pointer views. Existing validators still control publication. Diagnostics and the plan describe experimental changes. The command selects the Cargo roots and configuration. A caller need not know which transitive dependency needs an adaptation.

**Release comparison.** The manually selected run `run-z2ztnb` and automatic runs `run-AtCH8I` and `run-LXzwFY` produced identical unit records for the 13 libraries, the same Rattle executable hash and the same four execution records. Both public demangling functions agreed with the original Rust implementation on 27,521 inputs. The separate stack comparison `run-XtcO7r` passed, including the trace check for one failed allocation and 54 starts with 2, 4 and 8 MiB stacks. Failure by unwinding remains outside the Rattle execution model.

**Parallel work and mappings.** The [arena client](../scripts/rattle/translator/audit/arenas/main.rt) asks the [native host](../scripts/rattle/translator/audit/arenas/host.rs) for a 1-, 2- or 4-worker pool. It uses the locked Bald Rayon fork, `Par::broadcast`, `Reservation::anonymous_noreserve` and `trim_for_arena`. Three rounds reused each pool. Seven distinct worker threads mapped 21 four-MiB ranges, each trimmed to an aligned two-MiB region. Rattle checked every byte of the 42 MiB retained across the batches at the original addresses. Per-thread syscall traces matched all requested mapping flags and all discarded and retained range releases by address, length and multiplicity. Rattle rejected replacing or dropping the owner while continuing to use a borrowed slice. The four trusted imports cover creation, fill, borrow and destruction. This exercises actual workers and page ownership. The Rust side still implements scheduling, allocation and the unsafe mapping boundary. The diagnostic host logs addresses and makes no throughput claim.

**Direct translation.** `./run probe bald-par bald-error-core bald-memory-advice --release` (`run-xEegOt`) passed MIR for Anyhow, bald-error-core, bitflags and cfg_if. The remaining 10 packages failed or were blocked. Crossbeam needs Unix thread extensions. Either needs support for an unsized argument. The libc crate uses unsupported attributes and foreign declarations. The translator applied the union, callback and pointer passes automatically. It did not add trust declarations for libc or remove the Unix interfaces.


**Release timing.** The [benchmark](../scripts/rattle/translator/audit/demangle_bench.py) checked the staged hashes, Cargo package identities, features, original sources and driver result against `run-DjYYz1`. Each process scanned 27,510 names four times with both entry points, returning one aggregate instead of printing each result. The Rust baseline used Cargo release libraries and a thin-LTO driver with one codegen unit. Both implementations ran on CPU 0, with one warm-up each followed by 16 alternating pairs per series. Wall times include startup, input parsing, allocation and teardown.

| Series | Rust median wall | Rattle median wall | Median paired wall ratio | Median paired CPU ratio |
|---|---:|---:|---:|---:|
| Concurrent with tests | 642 ms | 635 ms | 0.941 | 0.956 |
| After tests | 385 ms | 329 ms | 0.820 | 0.845 |
| Repeat after tests | 403 ms | 322 ms | 0.836 | 0.832 |

Ratios divide Rattle by Rust within each pair. This measures the demangler workload on this machine. It does not establish a speedup for the linker, identify the reason for the difference or compare parallel scheduling performance.

**Regression checks.** The 78-test suite including ignored tests passed. A new test for isolating a rejected consumer passed alongside both other field extraction tests after the rollback refactor. The translator audit, formatting checks and Clippy with warnings denied passed.

## Demangler checkpoint on 28 December 2026

The [reproduction commands](../scripts/rattle/translator/README.md#comparing-the-demangler) now exercise automatic rule selection. The previous workspace figures below are unchanged. This checkpoint covers one dependency closure.

* All 13 packages in the `bald-demangle` closure reached MIR (`run-HJPTqQ`). A full build then exposed 92 unresolved references from 13 Rust 2015 test call sites in `rustc_demangle`. Qualifying the calls fixed the build (`run-J2wKd6`). No tests were removed. The final pass also checks rustc test MIR constant data and rejects a changed `stringify!` result. One assertion failure message gains the `crate::` qualifier.
* The [expression parser](../crates/bald-itanium-demangle-expr/src/lib.rs#L73) transfers its tree through a generated consuming helper in the parser crate. Rust's success path constructs the result then drops `subs` and `context`. The helper drops them before the caller packages the result. The translator checks for intervening effects. A fixture checked allocation identity and drop order at optimization levels 0 and 3. This does not establish identical stack usage or behavior during unwinding.
* The eight-package Itanium comparison (`run-hK10iU`) checked GNU and LLVM spellings for 14,966 names and exercised six depth cases up to 10,000. The public dispatch comparison (`run-li1XU2`) included those 14,966 names, 12,544 MSVC symbols and 11 dispatch cases. Each implementation ran twice per comparison. The 27,521-line public output matched byte for byte, including rejection versus successful unchanged spelling. The original Rust source hashes for both edited packages match the pre-rewrite hashes in the plan.
* These runs exercised compatibility mode with the abort-on-panic worker adaptation. The checks do not prove functional equivalence, test the entire linker or measure release linker performance.

**Timing.** With the other tests finished, the dispatch driver took a median 134 ms in Rust and 110 ms in Rattle. The median paired Rattle/Rust ratio was 0.84. The same check during regression testing gave a paired ratio of 0.94 with much noisier timings. Each sample used the binaries from `run-AuxG4z` (same published target and output as `run-li1XU2`), CPU 0, one warm-up per implementation, 16 alternating pairs, the combined TSV on stdin and stdout redirected to /dev/null. This includes startup, formatting and output. The libraries had debug assertions enabled. A release comparison that isolates demangling is still needed before drawing performance conclusions.

**Regression checks.** The full 77-test suite, including ignored tests, passed. The new Rust 2015 test added during the run passed separately. Formatting, Clippy with warnings denied and the translator audit passed.

## Checkpoint on 27 December 2026

The last workspace probes generated 348 of 1,623 Bald packages and 48 of 66 external packages. The table counts packages that passed the Rattle front end through MIR. These are incomplete surveys and the CLI correctly returned failure for each. Every previous pass survived both experiments. All three surveys predate the local union move rule.

| Options | Bald | External | Total out of 396 | Local run |
| --- | ---: | ---: | ---: | --- |
| Default | 125 | 10 | 135 | `run-p4Ppzw` |
| Callback tables and raw views for Anyhow | 132 | 11 | 143 | `run-J69SlH` |
| Also adapt thread joins for bald-stack-work | 135 | 11 | 146 | `run-tYN8Y9` |

**What ran.** The translated [stack worker](../crates/bald-stack-work/src/lib.rs) passed a full Rattle build. Rust and Rattle matched twice on the [comparison](../scripts/rattle/translator/fixtures/stack_work.rs), including a refused spawn and 54 successful launches. The [trace check](../scripts/rattle/translator/audit/stack_work.py) confirmed stack requests of 2, 4 and 8 MiB. Rust resumes unwinding with the original panic payload. Rattle aborts the process, so this adaptation remains opt-in. A separate proved [pointer client](../scripts/rattle/translator/audit/raw_views) exercised 256 values, checking addresses, dispatch tables and mutations. The original caller without the necessary permissions was rejected.

**What remains open.** Anyhow still reports 23 proof diagnostics per build variant. The isolated callback benchmark took a median 1.52 times Rust's wall time across 16 paired samples, with Rattle slower in 15. This warrants investigation before accepting the translation. The [local union move rule](../scripts/rattle/translator/src/union_moves.rs) kept the same optimized Rust instructions for two examples and passed the destructor and invalid-size tests. Its Rattle test confirms that a missing validity proof still blocks the build. It does not cover stored unions.

The release inventory (`run-TuSoUg`) captured 1,556 target units. Forty-six Bald units reference 15 memchr entries. The binary, input scanner and script parser state all instantiate both SSE2 and AVX2 searchers and prefilters. The two stored unions are 224 and 160 bytes, both aligned to 32 bytes. A scratch representation passed MIR for a small example but failed on raw memory obligations. The actual dependency also requires CPU feature attributes. Keep both vector paths and the original function selection.

The final `bald-par` probe (`run-3bT4us`) confirmed one move in Crossbeam's `atomic/atomic_cell.rs`. The next interface failure is the import of `std::os::unix::thread::{JoinHandleExt, RawPthread}`. Either also fails on an unsized trait argument. All seven packages were generated and none passed MIR.

Current commands from `scripts/rattle/translator` use automatic selection. The opt-in survey variants above are historical.

```sh
./run probe
./run compare bald-stack-work fixtures/stack_work.rs
python3 -B audit/stack_work.py
./run probe bald-par
./run inventory bald memchr twox_hash bald-stack-work bald-ragged-table bstr libc crossbeam_utils crossbeam_epoch either anyhow once_cell typenum linux_raw_sys fearless_simd --release
```

## Original failures and regression checks

Run [the audit harness](../scripts/rattle/translator/audit/check.py) from the translator directory using the same Rust environment as the translator. It builds an isolated copy of the tool offline, generates packages, compiles the original and staged Rust with the same rustc and runs the same driver against each. It exits nonzero on differences. The original failures all occurred before the Rattle compiler ran. The table preserves those observations. The harness also runs a separate Rattle probe to test report isolation.

| Case | Original | Generated | What happened |
|---|---|---|---|
| `signature` | 3 | 5 | A helper takes `[u8; N]`. Specializing `len::<3>` removes the generic parameter. The replacement constant lives in the body, so the signature silently resolves to the module's `const N: usize = 5`. Type inference supplies the wrong array size. |
| `line` | (3, 2) | (3, 3) | Inserting a line in a specialized function changes a later `line!()` outside the function. Excluding macros inside the copied body does not protect other source locations. |
| `shadow` | 1 | 2 | A locally defined `cfg!` matches its input tokens. The configuration pass replaces the matched target predicate with `all()`, selecting another macro arm. |
| `tokens` | true | false | The same replacement changes the input of `stringify!`. The tokens were data. |

The specialization, slice identity and built-in configuration controls each underwent a rewrite and retained their results of 8, false and true. These controls prevent a blanket refusal from passing the audit. The harness checks the expected diagnostic category for each rejection. A rejection counts toward closure only when it identifies the unsupported construct. An unrelated compiler error is insufficient.

The three private helpers specialized in the saved workspace survey have signatures independent of the specialized value. A targeted search in the six transformed Bald source trees found no direct `line!` or `column!` uses. This inspection cannot rule out effects introduced by macro expansion.

## Evidence and limits

| Area | Evidence | Still open |
|---|---|---|
| Cargo graph and staging | The saved workspace plan and probe keys agree on 391 packages. All 391 generated BUILD files were present. All 377 trees marked identity matched the original file bytes. | Identity describes source only. Features, cfgs, paths and environment can change behavior. |
| Build scripts | 20 of 24 library script outputs imported. Four native link requirements blocked. Four generated option files previously matched Cargo byte for byte. | The adapter uses a pinned Cargo directory layout and scans cached directives. Dynamic cfgs, nested includes, external files and some native inputs are unresolved. |
| Constants | RELR uses derived widths 4 and 8. Retpolines, ARM errata and WebAssembly use private specialization. | External macro and caller effects remain possible. ARM errata's test closure is blocked. Derived-constant and private-helper transformations have different safety conditions. |
| Pointers | The WebAssembly test configuration includes a slice equality rewrite. The ordinary workspace configuration for that crate only specializes a helper. The independent slice control retained unequal lengths at the same address. | No general unsafe-pointer support. The tests below cover shared scalars and slice identity. |
| Application reductions | The saved dev-profile comparison covers 1,556 units, 141,923 retained bodies, 603,850 references and 854,065 concrete item records. Only the Crossbeam candidate passed both Rust checks. | No Rattle interface pass for any of the three dependencies. The original run used displayed identities and source locations. They cannot establish ABI or behavioral equivalence. |
| Front end | 345 Bald packages generated, 113 passed MIR, 219 blocked by upstream probes, 11 failed interface generation and 2 failed MIR. Of 46 generated external libraries, 10 passed MIR. | One Bald pass is a Windows-only crate with its body excluded. No count here represents completed ports. |
| Proofs and runtime | The owning slot example passed a Rust test and Rattle MIR. Its Bazel build stopped at proof obligations for transfer and drop. | Preserve the unsafe contracts. No substitute implementation or proof waiver has been accepted. |
| Performance | Earlier RELR experiments distinguished sorting from encoding. | There is no full-linker parity measurement. Earlier manually translated variants cannot establish timings for the current generator. |

**Evidence provenance matters.** Before this audit, `target/selection/plan.json` described a 73-package generate command. The adjacent probe file only described `bald-elf-relr`. The files were valid individually but belonged to different runs. The old CLI overwrote the plan before a probe and could exit before replacing probe results. The reach report could likewise precede its probe files. An earlier success must never be attributed to the latest plan just because both files exist.

## Results for the fixes

On the working tree and toolchains above, run the commands under Reproduction with default dev features.

* **A1.** The argument and nested return type cases now stop at the signature check. The pass rejects a matching identifier or macro anywhere in the inputs or return type. It keeps the successful two-value specialization.
* **A2.** Line, column, file and tracked caller examples stop before publication. The caller case combines cfg changes with multiline specialization. The script tests also reject location-sensitive generated includes. The token check covers the transformed source tree and can reject harmless references. External macro expansions, implicit panic locations and caller tracking in dependencies remain outside this guarantee.
* **A3.** The shadowing, quoted call and quoted attribute cases are rejected. The adapter checks rustc macro identities. Disabled calls stay untouched. For unresolved calls the translator tests expansion with invalid predicates in private staging. It also compares expanded Rust before and after the proposed edits. Pretty-printed expansion is configuration-specific and loses hygiene information. The CRC probe selected `src/specialized/pclmulqdq.rs` and failed at `core::arch::x86_64`. No generic fallback was substituted.
* **B1.** Invocations have separate report directories and manifests with tool identities and report digests. The report test starts overlapping writers and completes them out of order, simulates interruption and verifies isolation on failure. The audit exercises probe, generate and failed selection through the CLI. Resolve the latest link once and follow the [reader instructions](../scripts/rattle/translator/README.md#audit-trail). The historical baseline above is independent of the generated paths.

### Cargo adapter checks (B2)

The [Cargo integration tests](../scripts/rattle/translator/src/cargo_tests.rs) create a local workspace with a shared host and target dependency. Under Cargo 1.100.0, the host build selected its own feature while the target used the default, disabled or explicitly restored feature. The selected test harness alone gained the dev dependency. The fixture checks build-script debug assertions, package optimization overrides, release and all features, and runs its own Cargo tests. The second generation reused the original generated file with a single script execution and reproduced both labels and edit records.

A normal artifact supplied for a test request, incorrect profile or features, native library, search path and link argument each produced a blocker. The CLI audit exercises plain and encoded rustflags and a computed environment key accepted by Cargo. The adapter checks observable target cfg differences. Backend tuning with unchanged cfg, macro aliases, indirect environment reads and flags injected by custom compiler wrappers remain outside the guarantee. The importer relies on this Cargo version’s artifact directory layout and cached stdout.

For the Bald check, build the tool once with `cargo build --locked`. Run `target/debug/bald-rattle generate bald-driver-options` twice with the same initially empty `CARGO_TARGET_DIR`. Use the printed report directories to compare plan hashes and generated labels. For each include, compare the bytes of Cargo’s corresponding `out` file with the staged source and the SHA-256 in the transformation record. Both runs generated the same 12 packages with identical labels and plan SHA-256 `33a1a48fc81c5f366c02694fc9482d899eaefe3203ef02aaedaf4506d1115631`. All four included files matched byte for byte in each run, covering `long_options.rs`, `driver_options.rs`, `schema.rs` and `macho_arity.rs`. These observations concern generation only.

The [resource checks](../scripts/rattle/translator/src/resources.rs) compare actual rustc reads with the original and relocated expansions. An existence probe alone cannot authorize a snapshot. The translator copies external text under a private relative path, and encodes binary data as the same byte literal rustc produces. Tests remove the originals before reading the generated code. Binary zeros and invalid UTF-8 survive the operation. A caller-location test checks the byte positions around an edited documentation attribute. The adapter refuses to follow symlinks or escape the package's resource root. Rustc's own inventory also lets it omit source files with unresolved environment keys when both the library and test compilations ignore the file. Its report lists the omitted path and digest.

The Cargo fixture now pins each temporary project's target directory. Concurrent tests using a shared parent target directory had allowed one script's link directive to affect another test. The tests require the specific expected directive. For registry packages the metadata query now matches the selected Cargo package ID and library target. Missing offline metadata is reported explicitly. The build uses embedded compiler adapter source in both passes. The CLI audit edits the on-disk adapters after building the tool and checks the resulting source digests.

### Derived constants (B3)

The [derived pass tests](../scripts/rattle/translator/src/derived.rs) check that definitions in a private module can forward renamed parameters through a macro call and an existing where clause. Public modules, re-exports and externally reachable generic methods are refused when adding a bound would restrict their API. The tests also check two failure modes of lifting an assertion. A block-local constant can shadow the parameter, and a macro defined later can shadow the original assertion at the new helper location. The adapter checks both bindings. Values 3 and 16 substituted into copies of Bald’s RELR source failed the width assertion before any output was published.

Two additional CLI cases protect associated reads. Removing an inherent constant can silently rebind a match pattern to a trait constant of the same name. An expression passed to a macro can retain its original span even when the macro also stringifies it. Both cases now produce explicit blockers. The positive control computes `[63, 31, 63]` from two concrete values through a macro and ordinary generic caller. General expansion editing and arbitrary open generics remain unsupported.

The [RELR driver](../scripts/rattle/translator/fixtures/relr.rs) compares the complete in-place sorted slice and the encoded words. The original 768 cases plus 1,313 new cases cover duplicates, mixed residues, the last even addresses, all bitmap slots and consecutive full windows. All 2,081 outputs matched. All 13 upstream tests passed under the existing Rattle checks, including the expected panic for an odd address after wraparound. The [code generation check](rattle-const-generics.md) found no change to the encoder instruction sequence. These tests do not establish equivalence for arbitrary inputs.

### B4. Pointer conversions

The [pointer tests](../scripts/rattle/translator/src/coerce.rs) compare original and generated Rust in ordinary and test configurations. They exercise aliases, left-to-right evaluation, equal contents at distinct addresses, empty slices, zero-sized elements and the same address with different lengths. The [Rattle fixture](../scripts/rattle/translator/fixtures/pointers.rs) runs four thin conversions and seven slice calls under the original Rust and generated Rattle harnesses.

Two inference cases explain the chosen forms. Dropping the explicit argument in `ptr::eq::<[u64]>` can let an array default to i32. The helper retains the element type. Casting `&1` with `as *const _` can also lose the expected u8 type. The translator uses `::core::ptr::from_ref`. Mutable, owned and wide-pointer arguments are outside the scalar rule.

Opaque macro substitutions are declined because another expansion can observe the same tokens. Standard assertions are special because their default panic text contains the condition. The adapter extracts the original literal from rustc and preserves it as an explicit message, declining ambiguous or format-sensitive cases. A failing assertion checks the payload and its type in Rust. Source locations in diagnostics can still differ between toolchains.

#### Borrowed storage in Bald's global names

[NamePtr](../crates/bald-global-name/src/lib.rs) separates a shared byte slice into a non-null pointer and a 32-bit length. Bald packs the length with other fields. The [automatic pass](../scripts/rattle/translator/src/slice_start.rs) recognizes a direct, type-checked standard conversion from a shared slice followed by a thin pointer cast. It supplies a [proved inline helper](../scripts/rattle/translator/src/slice_start/SliceStart.antt). The proof keeps the data pointer, including provenance, the slice bounds and shared element permissions. It does not assume a first element exists. The separate pointer harness exercises zero-sized elements.

The [contract bundle](../scripts/rattle/translator/audit/name_ptr) is a manual verification step. Its loader checks the original and translated digests, the exact signatures and live rustc definitions before adding ghost imports and clauses. It retains the production function bodies after automatic translation. The constructor proof checks the original fallible narrowing, the actual panic message and the tracked call location. For a returning call it gives the original address, exact length, valid slice parts and permission to read that list of bytes during the original borrow. A length below 2^32 is sufficient for termination. Panic requires overflow. For a nonempty view, the proof opens the first byte's shared permission and closes it again to establish allocation provenance across the cast. An empty view needs no backing allocation.

The unsafe getter requires the matching pointer, byte model, length and read permission. Given those, its returned slice models those very bytes. The [safe client proof](../scripts/rattle/translator/audit/name_ptr_client/Caller.antt) passes the constructor's actual pair to that getter. It proves the byte sequence equals the input with the same overflow condition. No extra axioms were used. The constructor and getter cannot protect arbitrary Rust callers who violate the unsafe contract.

The [executable audit](../scripts/rattle/translator/audit/name_ptr.py) verifies the published build and adds that client in a private copy. Original Rust and optimized Rattle passed 2,279 byte-for-byte read-backs, including a vector with no allocation and every subslice of 66 bytes. A false length, a shifted address, a getter returning an empty slice and a claim that every round trip returns empty each failed in the expected proof module. On this x86-64 target the optimized Rattle slice start is a move and return. The split and the round trip have the same five instructions on success. Their only branch is the narrowing overflow check. This is a local code-generation check.

#### Comparing borrowed strings and byte slices

Rust permits distinct implementations of `PartialEq<str>` and `PartialEq<&str>` on one type. The same issue arises with byte slices. [The comparison pass](../scripts/rattle/translator/src/equality.rs) preserves the sole right-hand comparison body by destructuring one new reference in its parameter. Where both implementations exist it accepts specific matching field comparisons, forwarding calls and byte views. The [rustc adapter](../scripts/rattle/translator/compiler/resolve.rs) identifies calls to the same inherent byte view in each configuration. A test supplies an extension trait that intercepts the second `as_bytes` on an extra reference. It must stop generation even when the trait is visible only in tests. The fixtures also reject custom inequality, distinct answers, unrelated side effects, explicit calls and opaque operand sites. The accepted comparison fixture ran under original Rust, generated Rust and Rattle.

All eight packages selected for [symbol patterns](../crates/bald-symbol-pattern/src/lib.rs) generated. Four native tests passed. The eight unsized comparison groups produced by macros in bstr were left intact and recorded as a note. The Rattle dependency checks stopped at libc's attributes and memchr's union. This gives no Rattle execution result for the pattern matcher.

### B5. Application-specific reductions

Each Rust capture must cover the target libraries and binaries in Cargo’s unit graph. The wrapper publishes complete files with unit headers and rustc definition hashes. Re-exported references can have different display paths, so the reducer uses compiler identity to match them. The ordered validation also compares printed information, source locations and the selected configuration. The report inventories direct expression references by consumer. This excludes host tools and can miss implicit and type-only dependencies.

The [reach tests](../scripts/rattle/translator/src/reach.rs) cover an initializer, a function pointer, operator dispatch, destruction, a macro and a feature-dependent call. A trait bound with no runtime call still fails Rust checking if the implementation is removed. A changed binding with an identical leaf name, a missing unit, duplicate targets and a changed configuration all invalidate the check. The staged subset is private to the selected binary.

The B5 run on the locked default-feature dev build of `bald` matched all 1,556 expected units, 141,923 retained bodies, 603,850 retained references and 854,065 concrete item records. Removing only `AtomicCell::into_inner` and its local helper accounted for the two missing bodies and six references. Rust rejected the three Either proposals as a group. Anyhow had no proposals.

The command exited unsuccessfully after Rust validation. The three report files matched the invocation manifest. Crossbeam stopped at the Unix thread imports and Either at the unsized `str` macro argument. Anyhow stopped earlier than in the historical run. The environment scan considers even conditionally loaded source files and rejected `option_env!("RUSTC_BOOTSTRAP")` in `nightly.rs`. The module is gated by `error_generic_member_access`. This is a conservative translator refusal. The probe now records generation failures independently so one such refusal does not suppress the others. None of the three passed Rattle MIR.

### B6. Differential execution

The [comparison driver](../scripts/rattle/translator/src/compare.rs) checks Rust, Rattle, Rattle and Rust in fresh directories. The two streams, termination status and output manifests must agree across all four executions. Negative controls cover changed streams, status, files, unstable output, symbolic links and silent success. A shell fixture exercises an expected exit of 17. Reports record source, executable and driver hashes, tool versions and build commands. A successful comparison only describes the observed outputs of the supplied trusted driver. It does not measure throughput or capture effects outside the working directory.

The RELR and retpoline drivers matched 2,081 and 768 stdout lines respectively. The [alignment driver](../scripts/rattle/translator/fixtures/align.rs) matched 13 stderr lines and a 232-byte binary output on each run. The file SHA-256 was `e052d973c2d81aca9828aa9c89cae3ffe9baae11319db148251e9e413ecb410e`. All three comparison reports matched the digests in their invocation manifests.

Additional drivers check linker data, including cases whose output alone would hide a wrong lookup. Each entry below ran against the original Rust and the generated Rattle implementation twice.

| Driver | Coverage | Matched stdout lines per run |
|---|---|---:|
| [RISC-V](../scripts/rattle/translator/fixtures/riscv.rs) | Multi-extension versions and diagnostics | 8,192 |
| [MSVC](../scripts/rattle/translator/fixtures/operators.rs) | Operator decoding | 520 |
| [Itanium](../scripts/rattle/translator/fixtures/itanium.rs) | All 65,536 two-byte codes, builtins and single-byte substitutions | 367 |
| [Script names](../scripts/rattle/translator/fixtures/script_name.rs) | Owned and borrowed lookup, mutable references, Unicode and malformed input | 270 |
| [Mach-O](../scripts/rattle/translator/fixtures/section_name.rs) | Section-name boundaries and reverse comparisons | 594 |

The RISC-V suite also exercised every pair of the 268 extensions for both RV32 and RV64. The [constant text pass](../scripts/rattle/translator/src/utf8.rs) checks rustc's own evaluation of each recognized table and emits a compile-time comparison with its source array. Mutating a table after generation must break the check. The ASCII helper is restricted to constant use. Tests reject variants with runtime callers or escaping function pointers.

## Completion backlog

Keep one active milestone at a time. Mark a row closed only with the source revision, command, configuration, observed result and a regression test where applicable. A documented unsupported case is a valid research finding. It does not count as working linker functionality. Keep the existing tests, native fast paths and Rattle checkout intact.

### A. Stop silent changes first

| ID | Status and code | Acceptance criteria |
|---|---|---|
| A1 | **Guarded** · [specialization](../scripts/rattle/translator/src/specialize.rs) | Preserve the binding in the entire signature or reject before generation. Check parameter and return types, nested const expressions and colliding module constants. The signature case must yield 3 or a specific refusal. Keep the positive specialization control working. |
| A2 | **Guarded** · [source edits](../scripts/rattle/translator/src/emit.rs) | Preserve observed source positions or explicitly decline affected inputs. Cover line, column, file and caller location, including uses outside rewritten functions and in included source. Test edits that span several lines and multiple passes. |
| A3 | **Guarded** · [configuration pass](../scripts/rattle/translator/src/script.rs) | Distinguish real predicates from shadowed macros and opaque tokens. Both token cases must retain their original output or be rejected with a reason. Recheck actual cfg, cfg_attr, nested operators, feature values and SSE2. The optimized CRC path must still reach its intrinsics. |

### B. Establish the supported boundary

| ID | Status and code | Acceptance criteria |
|---|---|---|
| B1 | **Isolated** · [report lifecycle](../scripts/rattle/translator/src/main.rs) | Bind the plan, probes, summary, reach decisions and validation results to one invocation and toolchain. Test probe followed by generate, failed selection, interrupted run and overlapping invocations. Consumers must detect stale or incomplete records. Preserve the measured baseline independently of temporary paths. |
| B2 | **Guarded** · [Cargo adapter](../scripts/rattle/translator/src/graph.rs) | Check target vs host, feature switches, test-only dependencies, build overrides, native directives and generated data against Cargo. Detect unsupported target-feature overrides and computed environment names explicitly. Demonstrate a cold and cached run with the same result. Keep linked native code blocked until its actual integration is measured. |
| B3 | **Guarded** · [derived constants](../scripts/rattle/translator/src/derived.rs) | Exercise associated reads, assertions, macro-generated callers, visibility and forwarding across modules. Check invalid widths and rejected open callers. Compare the generated encoder to Rust, including output order, duplicates and boundary addresses. Keep the original sort and bitmap strategy. |
| B4 | **Guarded** · [pointer rewrites](../scripts/rattle/translator/src/coerce.rs) | Differential tests for thin casts, empty and zero-sized slices, equal contents at different addresses, side effects, aliases and single evaluation. Refuse unverified metadata or ownership changes. Exercise both library and test configurations. |
| B5 | **Configuration-specific** · [reachability](../scripts/rattle/translator/src/reach.rs) | Confirm every expected target unit was captured. Test implicit trait selection, compile-time obligations, function pointers, drop, static initializers, expansion sites and duplicate names. Require per-configuration validation and stable definition identity, with negative tests for changed bindings. Keep reduced APIs out of ordinary library and test builds. |
| B6 | **Repeated runs** · [comparison](../scripts/rattle/translator/src/compare.rs) | Record exact tool versions, source digest and command with results. Compare observable behavior beyond successful stdout wherever applicable, including errors, exit status, generated files and deterministic repeats. Run the broader format check on standalone drivers too. |

### C. Finish Crossbeam as the first dependency

The original x86-64 Linux dev-profile capture for `bald` selected `crossbeam-utils` 0.8.23 with `default,std`. Five units directly referenced its definitions in expression records. This includes uninstantiated bodies and does not inventory every type, implicit operation or runtime call.

| Consumer | Features | Direct references |
|---|---|---|
| bald-input-name 2.1.0 | none | AtomicCell new, is_lock_free, load and store |
| bald-pool 11.0.0 | none | Backoff new and spin |
| bald-rayon-core 1.16.0 | none | Backoff new and spin, CachePadded new |
| crossbeam-epoch 0.9.21 | alloc, std | CachePadded new and AtomicConsume load_consume |
| crossbeam-deque 0.8.8 | default, std | Backoff new, spin and snooze, CachePadded new |

Bald-rayon 1.15.0 uses the customized core. No direct expression reference from these consumers names the Unix thread extension. The application check below tests whether it can be excluded. Keep swap and destruction in scope even though the direct calls above do not list them.

The native input-name and pool library suites passed 6 and 13 tests respectively. Standalone Rayon lockfiles select crossbeam-utils 0.8.21. The [native baseline](../scripts/rattle/translator/audit/crossbeam.py) copies the sources selected by Bald into an isolated test workspace, checks versions and feature sets and exercises the upstream library and integration tests. Its temporary lock can resolve additional test dependencies. The script is separate from the translator. The native run covered 39 test executables with 604 passes, zero failures and three upstream ignores (the unbounded repeat test and two stack-size cases). These are Rust tests on complete libraries. They cannot establish that a reduced or Rattle implementation works.

1. Identify the exact target and features required by Bald's customized Rayon, epoch, deque, pool and input-name code. Publish the boundary of any application subset. Retain all compile-time checks and test the actual consumers.
2. **Validated exclusion for the selected Bald configuration.** Resolve the Unix `JoinHandleExt` and `RawPthread` dependency through validated exclusion or faithful native integration. Demonstrate handle ownership, lifetime, joining and failure behavior. Do not replace the scheduler, backoff or cache padding.
3. Preserve the lock-free function-pointer assertion and original load, store, swap and drop semantics. Verify the optimized dispatch stays selected. Test concurrent stress, panic paths, exactly-once destruction, ordering and alignment. Record unmet proof obligations and trusted foreign contracts separately.
4. Require Rattle interface, MIR, Bazel build and relevant original test suites. Compare behavior and performance against Rust for the same operations, thread counts and representative link workloads. Measure throughput, latency, allocations and peak memory. Attribute any regression before accepting it. A fundamental language limit closes the investigation only with a minimal reproducer and an explanation of why preserving the production behavior is blocked.

#### C2. Scoped Unix thread handles

The locked x86-64 Linux dev build with default features passed both Rust checks. The reduction retained 141,921 bodies, 603,844 reference records and all 854,065 concrete item records across 1,556 target units. The 16 removed records belong to four bodies and their references. Two bodies were the earlier union method and helper. The other two were `as_pthread_t` and `into_pthread_t`. All three report digests matched the invocation manifest. This check covers only the selected binary and configuration.

In Crossbeam 0.8.23, `ScopedJoinHandle::as_pthread_t` locks the shared handle slot and borrows the underlying thread ID. The consuming `into_pthread_t` calls that accessor. Consuming the scoped wrapper does not take the inner join handle from the scope. The scope still joins it and reports an unhandled child panic. The Rattle Rust dialect exposes joining through its private thread state but does not expose the matching Unix handle API. A numeric thread ID is insufficient to implement this contract.

The [reducer](../scripts/rattle/translator/src/reach.rs) considers an isolated private Unix extension module only during a closed-application check. Its imports and generic trait implementations are removed together in the temporary overlay. The selection rule contains no Crossbeam identifiers. A separate `AsRawFd` test checks an unused wrapper through Rattle MIR and checks retention for a Rust client that uses the wrapper.

The [native fixture](../scripts/rattle/translator/fixtures/reach/scoped.rs) uses channels to keep a child live while the parent obtains its raw ID. The ID must match the child’s `pthread_self()`. The borrowed case joins explicitly. The consuming case observes a child panic through the enclosing scope. Rust rejects using the consumed wrapper again. A caller using either method keeps the module, and a caller requiring only the trait bound makes the application recheck reject removal. A client using ordinary scoped threads passes on both complete and reduced Rust sources, including borrowed stack mutation, join results, panic propagation, exactly-once destruction and rejection of escaping handles. The reduced API rejects the raw-handle client. These tests exercise Rust behavior. They do not validate a Rattle pthread implementation.

**Rattle result.** The command returned nonzero after passing interface generation. That earlier probe saved only the first 12 lines. Current probes retain the full compiler output. A direct rerun of the same staged library with edition 2021, features `default,std` and the prebuilt interfaces confirmed six MIR diagnostics.

| Generated source | Diagnostic |
|---|---|
| thread.rs 206 | Crossbeam returns collected child panics. Rattle’s dialect defines the error type as Infallible because panics abort. |
| thread.rs 335 | The thread builder lacks Debug for a derived implementation. |
| atomic/atomic_cell.rs 1101 | The optimistic fallback uses ptr::read_volatile, which did not resolve. |
| atomic/atomic_cell.rs 1126, 1145, 1172 | The pointer casts in store, swap and weak compare-exchange each require type information. |

The diagnostic count does not establish six independent root causes. Changing panic behavior, using a plain read in the optimistic path or routing lock-free operations through a lock would change the comparison. No such change was made. There is no Rattle execution or performance result for Crossbeam yet.

#### C3. Atomic dispatch

Bald's x86-64 input-name resolver stores a pointer to the current SIMD implementation. Its initial value is the resolver itself. The only collected instance of Crossbeam's private atomic load in this configuration takes `for<'a> unsafe fn(&'a [u8]) -> usize`. The input-name client retains its lock-free assertion and both SIMD implementations.

The [reducer](../scripts/rattle/translator/src/reach.rs) separately considers the entire unused generic function containing the resolved standard panic catcher and the isolated Debug derive on the scoped thread builder. These are omissions from the application subset. A real scoped-thread client keeps the panic handler. A feature-controlled client uses a generic panic catcher and formats a derived type. Both are retained when called. A similarly named local function is outside the rule.

Before specializing the load, the full dev-profile Bald check accepted four exclusions. These were the unused by-value conversion, Unix extension module, scope function and builder Debug derive. The comparison covered 1,556 target units, 141,915 retained bodies, 603,814 retained reference records and 854,065 concrete item records. The cuts account for 52 body and reference records. With only these exclusions and four inferred pointer annotations, Rattle reported a single remaining MIR failure on `read_volatile`.

The [layout pass](../scripts/rattle/translator/src/reach/layout.rs) recognizes one specific expanded acquire-load pattern. It requires one volatile owner, one concrete instance, identical fast operations, and an exact size and alignment predicate resolved to standard operations. Rustc checks the conditions in order. For this instance, the zero-sized, 8-, 16- and 32-bit cases must fail, and the 64-bit case must succeed. The resulting constants remain in the generated library. Inverting the final assertion makes Rattle reject it. The original acquire load, transmute, release store, acquire-release swap and destructor remain. No volatile operation is emulated. The generated load and its dependent APIs require a private marker implemented only for the observed pointer type. A second load type in the original trace blocks specialization. A generated client trying to load `[u8; 8]` fails trait selection despite having the same byte size.

A separate pointer pass fills in intermediate inferred types at repeated macro inputs only when the expanded changes match the exact number of inferred casts and Rust MIR is unchanged. A regression case with a stringified copy fails closed. The layout pass and the pointer pass inspect syntax and compiler evidence. Only the tests and audit drivers identify Crossbeam by name.

**Full application result.** The final `./run reach bald crossbeam_utils` reproduced those counts and passed its separate layout check. The third Cargo check compared every other unit's ordered definitions and references and checked the specialized library's retained calls, selected load and layout guards. It did not compare concrete item counts across the specialization. Both `validated` and `layout_validated` are true. The four pointer annotations and the specialized library passed Rattle interface and MIR generation. Report hashes matched the invocation manifest. The generated library label matched the focused client's build and the proof attempt. The result is scoped to this one selected dependency and configuration. It does not establish that the whole linker translates.

The [native stress client](../scripts/rattle/translator/fixtures/reach/dispatch.rs) exercises four concurrent workers, publication of a relaxed payload through the atomic function pointer, and owning slots including panic cleanup. Each successful run observes 42 and exactly 40,003 destructor calls. The [dispatch audit](../scripts/rattle/translator/audit/dispatch.py) compares optimized x86-64 Rust disassembly for the original, staged and alternate-static clients. The load and store each use a single memory move and return. Swap uses a register move, memory exchange and return. The test normalizes the static displacement. This narrow code generation check does not establish Rattle runtime performance or prove memory ordering.

#### C4. Client initialization and proofs

| Rattle check | Result |
|---|---|
| Local AtomicCell with the same entry type and lock-free assertion | MIR passes |
| Static `MaybeUninit::<usize>::uninit()` | MIR passes |
| [Initialized static](../scripts/rattle/translator/fixtures/reach/initialized.rs) containing 42 | MIR fails with InvalidConstant |
| [Static AtomicCell client](../scripts/rattle/translator/fixtures/reach/entry.rs) | MIR fails with InvalidConstant on the initializer |
| A static declared inside an extern block | Rattle explicitly rejects extern statics |
| [Typed storage prototype](../scripts/rattle/translator/fixtures/reach/typed.rs.in) with atomic accesses | Focused client passes MIR |

The interpreter at `compiler/interpreter/src/machine/freeze.rt:191` explicitly requires every byte of a MaybeUninit constant to be uninitialized. This is a constant representation limit. The standard library has a const constructor, but the compiler cannot freeze this result.

The typed prototype keeps one statically initialized function pointer inside an UnsafeCell. A constant reference views it through the pinned transparent AtomicCell representation. The prototype requires a new unsafe Sync implementation and a raw pointer cast. It relies on compatible layouts and interior mutability, permanent storage, all accesses using the lock-free atomic API, and every written value remaining a valid live function pointer. It is confined to the audit. Layout equality alone cannot justify generating such a conversion. No lazy initializer, scheduler change, SIMD substitution or Rattle compiler patch was used.

The [input-name audit](../scripts/rattle/translator/audit/input_name.py) uses a fresh Cargo target directory and a wrapper that substitutes two exact source roots. It checks that Cargo actually invoked both replacements. It builds the staged Crossbeam library and an isolated copy of Bald's input-name crate with the alternate static. All six Rust tests passed, including every vector lane and the slice boundaries. The test keeps Bald's own feature detection, AVX2 and SSE2 code intact. This result covers the native client only.

Bazel reached theorem checking for both the generated library and test target. Each reported 671 errors. The printed sample includes raw pointer operations and missing proof goals, including the destructor. The compiler caps the displayed diagnostics, and the two targets overlap. These counts do not measure independent obligations. No proof waivers were added. These failures still block a Rattle executable using the full translated dependency.

#### C5. What can run independently

The combined `reach bald crossbeam_utils crossbeam_epoch` audit used three Rust compiler runs. Across 1,556 target units the reduction compared 141,906 retained definitions, 603,797 retained references and 854,065 concrete item records. It removed 78 records and checked the correspondence for 73 bodies with renumbered impls. Four candidate cuts in utils and five in epoch passed. The third run separately checked the layout-specific changes, including the anchors for constant bytes and relocations. Both libraries then passed Rattle interface and MIR generation.

The [focused client](../scripts/rattle/translator/fixtures/reach/backoff.rs) exercises alignment and stride of 128 bytes, atomic consume loads and backoff including reset. It retained the spin instructions. The ten upstream cache padding tests ran on original and reduced Rust and in Rattle. The client excludes the thread, synchronization, atomic cell and sequence lock modules. Its proof therefore does not resolve C4.

The [epoch audit](../scripts/rattle/translator/audit/epoch.py) ran the original, generated and focused Rust clients three times each. The concurrent client reclaimed 8,193 nodes exactly once. The optimized tag operations matched and the focused dependency preserved optimized Rust MIR. Rattle reported 51 proof errors in isolation including casts, lifetime requirements and static storage. Four test references also need the omitted thread module.

#### C6. Isolated performance checks

The [typed slot](../scripts/rattle/translator/audit/slot.py) uses one statically initialized, eight-byte function pointer with atomic access. Its Rattle proof failed when an atomic load was replaced by a plain read. Four workers ran 10,000 iterations apiece in ten runs. Optimized x86-64 uses one memory move for a load or store and a memory exchange for swap. Rattle also materializes the slot address. Each dispatch loop retains one indirect call.

The [scan](../scripts/rattle/translator/audit/scan.py) uses the same dispatch design with [proved SIMD scans](../scripts/rattle/translator/audit/nul_scan/vector_scan) at widths 16 and 32. The width-specific proofs establish bounds, the absence of earlier zeroes, and a zero at an in-range result. Substituting a scan for byte 1 failed proof despite retaining the bounds. The client uses Bald's original `find_nul` and `c_str` bodies. It exercised 152,096 combinations of start, length and first zero through length 96 plus nine longer boundary sizes. Restricting available CPU features selected 16 in Rust and in the Rattle platform build. The normal run selected 32. A fixed-width build proved without additional axioms. The platform build explicitly assumes one foreign CPU predicate. The named static dispatch still loses the stronger functional postcondition available on a direct scan call. Runtime comparisons cover that gap for these inputs.

| Alternating single-core samples, 16 per implementation | Iterations per sample | Rust CPU ns | Rattle CPU ns | Rust wall ns | Rattle wall ns |
|---|---:|---:|---:|---:|---:|
| Atomic dispatch | 20,000,000 | 2.930 | 2.680 | 3.150 | 2.773 |
| NUL scan with dispatch | 11,999,365 | 11.587 | 11.452 | 11.878 | 12.099 |

Entries are medians per iteration including startup. The second workload used 731 ELF symbol lengths from the compiled native client, median 77 and maximum 583. Wall times varied substantially. These samples give no reliable evidence of a speedup, of equivalent performance on a linker workload, or of verification of the full dependency. The typed slot and scan are hand-written experiments outside the translator.

### D. Keep these open until the first dependency has a verdict

- **Either** now passes the [selected library and client checks](#either-on-28-december-2026). Check every new consumer's concrete dispatch.
- **Anyhow** passed the [release error tests](rattle-integration.md#error-ownership-and-context) with a one-word owner, native dispatch key and borrowed error views. Close the dependency's proof diagnostics and check generic trait callers, failure paths and performance before claiming equivalence.
- **Native linker paths** include mmap, allocator integration, SIMD, LTO helper bytes and native compression libraries. Inventory actual ABI and resource contracts before implementing each path. Check production algorithms and generated code alongside benchmarks. Keep unsupported host architectures separate from object formats.
- **Performance and assurance** require complete linker output comparisons, production workloads and existing assurance checks. Measure current generated source against the same Rust revision. Track the cost of idiomatic standard-library operations separately from costs introduced by translation. Full formal verification of Bald remains a longer-term objective.

### Borrowed input and byte search

The [search audit](../scripts/rattle/translator/audit/byte_search.py) checks a hand port of [Bald’s GNU x86-64 path](../crates/bald-byte-search/src/lib.rs). The driver pins the Rust source and manifest, extracts the entire nested `serial` function from [the GNU archive reader](../crates/bald-input-archive-index/src/insertion.rs) and checks the emitted assumptions and calls. It keeps the empty fast path, glibc's CPU-selected `memchr`, the original vector and borrowed subslices. The search uses one slice start, an explicit null branch and wrapping address subtraction. The contract uses natural subtraction and requires a non-null match to be at or above the start. The proof would fail if wrapping changed the index.

* The [foreign contract](../scripts/rattle/translator/audit/byte_search/checked_search/src/lib.rt) requires read permission over the exact nonempty interval. It specifies C’s conversion to an unsigned byte and the first matching address or null on a miss. The standalone executable and timed clients admit only this additional axiom. A manual proof connects the slice pointer, length and shared contents to the call. The public total function proves first occurrence or complete absence and separately proves the returned index is in bounds. Returning zero on every hit failed the first claim even though it preserved the bound.
* A separate test program trusts seven additional Rust imports including destruction. Its [host](../scripts/rattle/translator/audit/byte_search/host.rs) calls `mmap_host_input` and retains `LinkStorage` until cleanup. A [small C ABI](../scripts/rattle/translator/audit/byte_search/mapped_inputs.rs) separates the Rust toolchains. The two sides keep ownership local, with one handle per run. The bytes cross as a borrowed pointer and length. Rattle rejects using a file view after release or using a guard view across an exclusive refill. These checks rely on the trusted host preserving storage, the OS and files that stay stable and untruncated. The Rust shim, glibc, Linux mappings and machine code are outside the proof.
* Each of three runs covered 229,376 alignment and byte combinations, 24,578 cases next to inaccessible pages and ten file sizes from empty to just over 4 MiB. The test compares against Bald and a scalar reference, including the address and length of every returned name. It checks staged inputs through 4 KiB, repeat access from 64 KiB, missing files, scoped readers at four offsets, and cleanup. A trace matched all six read-only shared mappings and unmaps by size and address. The serial reader is exercised only as a serial reader. The parallel partitioning algorithm and the rest of the link remain open.

| Warm workload | Iterations per process | Rust CPU ns | Rattle CPU ns | Median paired CPU ratio | Rattle slower |
|---|---:|---:|---:|---:|---:|
| Short names, search loop | 11,999,232 | 11.57 | 13.64 | 1.171 | 57/64 |
| Same table, serial archive reader | 5,999,616 | 11.99 | 12.24 | 1.044 | 43/64 |
| 64 KiB, hit at last byte | 120,000 | 1,115.03 | 1,111.88 | 1.016 | 37/64 |

These are per-name medians over one pair of binaries per workload, alternating order in 16 pairs on each of CPUs 2, 0, 3 and 1, including startup. The ratios are medians of individual Rattle/Rust pairs. The table used 1,024 symbol lengths from a single unstripped test host (median 81, maximum 538), with nonzero filler and a trailing zero per name. Rust used an optimized x86-64-v3 caller with ThinLTO, Rattle used O3. The hot loops both call glibc, with an extra foreign adapter in the Rattle code. Short search alone was slower on each CPU. For the reader and the long search, the middle half of paired CPU ratios spanned 0.96–1.12 and 0.87–1.07 respectively. Treat those differences as uncertain. These timings exclude file loading and page faults during a link. Performance parity remains open.

## Reproduction

From the repository root in the configured Cloud workspace, use the commands below. The audit script intentionally returns a failure status while behavior differs. The full survey and application probe also return nonzero while dependencies remain unsupported. They run trusted Cargo code, take considerably longer and publish separate reports.

```sh
source /workspace/tooling/bald-env.sh
unset XDG_CACHE_HOME
cd scripts/rattle/translator
cargo fmt --check
rustfmt --edition 2024 --check compiler/*.rs fixtures/*.rs fixtures/reach/*.rs fixtures/reach/typed.rs.in audit/nul_scan/*.rs audit/byte_search/*.rs
cargo clippy --locked --all-targets -- -D warnings
cargo test --locked -- --include-ignored
python3 audit/check.py
cargo test --manifest-path ../../../Cargo.toml --locked --lib -p bald-input-name -p bald-pool --target x86_64-unknown-linux-gnu
python3 audit/crossbeam.py
./run test bald-elf-relr bald-wasm-room bald-x86-retpoline bald-arithmetic
./run compare bald-elf-relr fixtures/relr.rs
./run compare bald-x86-retpoline fixtures/headers.rs
./run compare bald-arithmetic fixtures/align.rs
./run probe crc32fast  # expected interface failure
./run probe
./run reach bald crossbeam_utils either anyhow
./run reach bald crossbeam_utils crossbeam_epoch
./run focus crossbeam-utils fixtures/reach/backoff.rs cache_padded
python3 -B audit/epoch.py --prove  # expected proof failures
python3 -B audit/slot.py --bench
python3 -B audit/scan.py --bench
python3 -B audit/byte_search.py --trace --bench
./run probe bald-global-name
./run build bald-global-name --contracts=audit/name_ptr
python3 -B audit/name_ptr.py
python3 -B audit/input_name.py
python3 -B audit/dispatch.py  # currently exits nonzero on the two initialized statics
label=$(python3 -c 'import json; print(json.load(open("target/reach/bald/report.json"))["labels"]["crossbeam_utils"])')
(cd target/isolated/rattle && bazel build --jobs=2 "$label")  # outstanding proofs
```

The translator suite includes the normally ignored compiler and Bazel integrations. The CLI audit rejected 12 inputs with the expected diagnostics and matched all eight positive controls. The report lifecycle and Cargo override checks passed. Formatting and Clippy passed. All four Bald suites passed in Bazel, including a fresh run of the modified WebAssembly harness. The full workspace survey above remains historical.
