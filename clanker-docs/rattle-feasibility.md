# How much of Bald can run under Rattle?

**The research target is Rattle’s Rust dialect on x86-64 Linux.** Preserve behavior and any deliberate optimization in the Rust source. For example, translate a standard sort to the corresponding standard sort and record any slowdown. A hand-tuned vector loop needs to keep its instruction selection and dispatch. If the translator cannot do that, it should report the blocker. Keep a production native implementation behind a visible boundary when appropriate.

The [Linux API comparison](rattle-integration.md#public-linux-calls-and-libc) illustrates that distinction. Rattle exposes many Linux calls directly. File-backed mappings, explicit page policy, thread-directed signals and callers that inspect C `errno` still need separate handling. Matching names alone would miss these differences.

## What counts as strictly better?

Compare against production Bald at the same revision on x86-64 Linux, the host Rattle currently supports. Record genuine platform limits separately. The host restriction alone does not rule out emitting other architectures or object formats. A narrower experiment supports only a claim about that slice.

For production adoption, require parity in observable behavior, supported workloads, resource use, throughput, latency and existing assurance, plus a demonstrated gain on at least one dimension. A new proof counts when it covers a real invariant of the implementation under review. Record its assumptions, the exact code it covers, any lost Rust guarantees or existing verification coverage, and build or maintenance costs. Report trade-offs and inconclusive evidence explicitly. Whole-linker performance parity remains untested.

Keep normal checking on migrated code wherever possible. Retain production native implementations where appropriate. Distinguish a checked caller using trusted foreign contracts from an unproved build, which loses Rattle’s safety guarantees even for safe code. Run the same applicable tests, differential oracles and benchmarks on the implementation being evaluated. Whole-linker verification remains a separate long-term goal.

## Translator update

**Correctness audit.** The translator now rejects four isolated cases that previously changed behavior after generation. See the [audit and completion backlog](rattle-audit.md) for the affected rules, reproductions and acceptance criteria. The measurements below apply to the tested inputs.

The [Rust translator](../scripts/rattle/translator/README.md) uses Cargo’s locked unit graph for the selected build. A compiler adapter reads resolved definitions, method calls, const arguments and reference adjustments. There are no package-name tests or saved source patches in the engine. Rattle’s checkout remains separate from the staging workspace. The earlier survey and Python pilot below are historical baselines.

### Cargo build scripts

The [build-script adapter](../scripts/rattle/translator/src/script.rs) consumes Cargo’s target results for locked Linux builds. It checks target library features, reads link directives omitted from Cargo’s JSON and stages generated source before the existing Rust analysis. The plan records emitted cfgs, environment names and the digest of each included file. Planning alone leaves scripts pending. Generation and later commands execute build scripts and require trusted sources.

An independent Cargo fixture emits Rust, text, two cfgs and an environment variable. It passed both direct Rattle interface and MIR generation and a Bazel test with the configured proofs. The test checks the actual generated values and the package version from Cargo metadata. A separate negative test covers omitted link arguments, missing files, directory traversal and symlink escapes.

The focused run for `bald-driver-options`, `bald-args-gnu-defaults` and `bald-script-parse-expr` generated all 73 selected packages. The two option spelling files, driver schema and Mach-O arity table matched Cargo’s four generated files byte for byte. This preserves the generated lookup structures. The Rust and Rattle adapters use the selected workspace packages’ versions and manifest directories. A package that embeds its manifest directory is checkout-specific.

### Checks on generated code

- The automatic RELR pass derives 4 and 8 from the callers and preserves both the compile-time width assertion and the slot calculation. It retains the original standard sort. All 13 unit tests and 2,081 differential cases passed. The [const-generic notes](rattle-const-generics.md) distinguish the generated version from previous hand-written performance experiments.
- All eight WebAssembly tests passed. Slice pointer equality evaluates each argument once and compares both addresses and lengths. An independent fixture covers same address with different lengths, different addresses with equal contents, function aliases and a local function with the same name.
- Arithmetic and x86 retpolines added five and four passing tests, respectively. These four suites total 30 unit tests. Another 12 passed in the RISC-V implications, MSVC syntax, Itanium AST and Mach-O section-name suites. The checks used standard application proof settings and cached upstream results. These results do not establish whole-linker performance or equivalence.
- [NamePtr](rattle-audit.md#borrowed-storage-in-balds-global-names) went through the translator, an explicit application proof bundle and a verified safe client. All 2,279 optimized cases matched Rust, including pointer addresses relative to each input and every returned byte. Four incorrect contracts or bodies failed proof.
- The ARM errata test request selected four libraries, including the real test dependency through bald-binary-read to bytemuck 1.25.2. With the selected features, bytemuck imports `core::arch::x86_64` and fails in Rattle. No test fixture or scalar implementation replaced it. The full workspace selects additional features and encounters the derive proc macro earlier.

### Workspace coverage

| Outcome | Bald workspace | External libraries |
|---|---:|---:|
| Inventory | 1,623 | 66 |
| Direct planning or generation blocker | 12 | 10 |
| Blocked before generation by dependencies | 1,263 | 8 |
| Generated | 348 | 48 |
| Passed interface and MIR | 125 | 10 |
| Failed interface generation | 6 | 18 |
| Failed MIR lowering | 1 | 3 |
| Generated but blocked by a failed probe | 216 | 17 |

The build-script adapter imported 20 of 24 target library script results. Four required native linking. Importing a result does not guarantee the source is translatable. For example, serde_core puts a generated include inside a macro definition. The workspace probe returned nonzero and retained the individual failures.

The previous survey generated 391 packages. This one generated 396. The gains were bald-coff-directive-sources, bald-coff-directives, bald-input-archive-index, bald-output-gdb-hash, fearless_simd and ruzstd. The one loss was bald-test-support-pe-run. Its previous MIR pass only exercised an empty Windows-gated crate on Linux. The environment scan now refuses its unresolved launcher. All 396 generated directories matched the hashes in their labels. The 333 workspace and 29 external source trees classified as unchanged matched Cargo's source directories byte for byte.

All 112 other previous Bald MIR passes remain. Thirteen more pass, including [global names](rattle-audit.md#borrowed-storage-in-balds-global-names), Mach-O section names, script environments and names, RISC-V extension implications, several Itanium and MSVC demangling libraries and PE ARM64EC names. A MIR pass does not include the final proof and test stages. The [differential checks](rattle-audit.md#b6-differential-execution) identify the cases that actually ran.

The initial script run appeared to unlock crc32fast. A separate configuration test showed that Rattle evaluates the SSE2 target predicate as false on this host. Rust enables fxsr, sse and sse2 by default. The translator now carries those predicates into staged code, even without a build script. With the optimized path selected, crc32fast reaches its PCLMULQDQ implementation and fails on `core::arch::x86_64`. Falling back to the generic implementation would invalidate the comparison.

The adapter can now handle some literal and repeated feature predicates inside macros. It still rejects the cpufeatures matcher. Keeping the real accelerated code selected exposes an unsupported attribute in fearless_simd. The relocated documentation in ruzstd no longer prevents generation, though twox_hash blocks its probe. Unsupported macro-generated comparisons remain visible in package notes, including bstr's eight comparison groups.

Rows count distinct workspace package keys and external library target keys in the locked default Linux workspace configuration. Conflicting external units sharing a target name are blocked, so external totals are not counts of unique registry releases. A direct stop takes precedence over blocked dependencies. Front-end failure counts describe the first observed failure for each package. Passing MIR is a weaker condition than passing a Bazel build.

### Application-specific reachability

The [reach command](../scripts/rattle/translator/README.md#application-reachability) analyzes the locked `bald` binary for x86-64 Linux with default features in the dev profile. The compiler sees references in uninstantiated bodies as well as concrete functions, statics and generated drop glue. These counts cover Cargo target units before final linking. They do not measure runtime frequency, byte size or coverage of public APIs.

| Dependency | Rust bodies | Bodies at collected source locations | Concrete item records across units |
|---|---:|---:|---:|
| crossbeam-utils 0.8.23 | 256 | 35 | 70 |
| either 1.18.0 | 139 | 0 | 0 |
| anyhow 1.0.104 | 124 | 79 | 2,527 |

With only the Crossbeam reduction applied, both Rust checks succeeded. The comparison covered 1,556 target units. The same 141,923 retained bodies, 603,850 resolved reference records and 854,065 concrete item records were observed in both traces. The eight missing records are the two removed bodies and six references inside them. In this original run all three dependency probes stopped at interface generation. The [updated audit](rattle-audit.md#b5-application-specific-reductions) reproduced the Rust counts with compiler identities and Cargo unit checks. The stricter environment scan now stops Anyhow before its interface probe. These counts describe the initial, single-dependency reduction only.

A source location can belong to multiple expanded bodies, and generic functions can have multiple instances. A zero count alone never authorizes removing code. These application-specific results are separate from the whole-library survey.

**Crossbeam.** The union is inside the by-value conversion in `AtomicCell::into_inner`. The selected binary uses load, store, swap and drop operations. The first reduction removed just that conversion and its local helper. The [scoped handle experiment](rattle-audit.md#c2-scoped-unix-thread-handles) validated exclusion of the Unix thread extension. The [combined check](rattle-audit.md#c5-what-can-run-independently) validated the resulting crossbeam-utils and crossbeam-epoch subsets across 1,556 target units. Both reached MIR. The validation compared 141,906 retained definitions, 603,797 references and 854,065 concrete records. A separate pass checked the layout changes. The lock-free function pointer check is still in the client.

Initialized MaybeUninit constants and outstanding theorems block the actual atomic-cell client. A focused backoff, cache padding and atomic consume client ran successfully with ten upstream tests. The [separate typed slot and SIMD experiments](rattle-audit.md#c6-isolated-performance-checks) exercised atomic dispatch and the original input-name API at runtime. These are hand-written experiments. Neither is a production replacement for the entire dependency.

**Either.** The candidate removed three source items producing four trait implementations. Rust rejected it because the crate deliberately contains compile-time checks of trait propagation for strings and slices. The checks and the original source remain intact. A matched pair of small Rattle probes accepted `AsRef<str>` and rejected `AsMut<str>`. Rattle’s core library provides a text form for AsRef and a slice form for both traits. AsMut lacks the corresponding text form. A general translation would need to preserve mutable string borrowing, UTF-8 validity, method selection and the original propagation checks.

**Anyhow.** The real `Deref` implementation was selected among the 2,527 Anyhow records. Borrowing an error trait object directly, mutably or immutably, passed Rattle MIR. Using the same trait object as `Deref::Target` failed at the interface stage. A translator could investigate explicit borrows through the existing error vtable. The probe's boxed trait object is only a language test. Replacing Anyhow's thin owning handle with that box would change its layout. Preserve error chains, downcasting, object lifetime, formatting and thread-safety guarantees.

**Unsafe primitives.** The [small fixtures](../scripts/rattle/translator/fixtures/reach) include acquire pointer loads, acquire-release word swaps and a transparent owning slot with a destructor. These passed MIR. The slot test exercised const evaluation and moving a String under Rust. A separate Rattle Bazel test stopped before execution at proof obligations for `transmute_copy` and `assume_init_drop`. No automatic ownership or atomic rewrite was enabled.

### Priorities from the dependency graph

Upstream counts below follow reverse edges in this workspace graph and count each workspace package at most once per dependency. These sets overlap. Removing a single blocker cannot be assumed to unlock every dependent.

- **Cargo integration.** 1,309 workspace packages depend transitively on the Rayon/Crossbeam chain. [Bald's Rayon build script](../third-party/rayon-core/build.rs) uses Cargo’s links key for uniqueness and prints a rebuild directive. It does not link a native library. Crossbeam scripts can set target and sanitizer configuration. The graph also has 1,248 workspace packages that depend on anyhow, whose build script checks compiler capabilities. The adapter accepts those script outputs for this target. Rattle rejects unions in crossbeam-utils and unsized values in either and anyhow. These first diagnostics now block most downstream probes. The next investigation should preserve the representation and behavior of those types.
- **Translation and language limits.** Examples include unsized trait arguments, unions, dependent constants outside the supported expression grammar, source includes outside the crate root and missing standard library operations. The first diagnostic alone cannot tell whether a general translation will preserve behavior. Keep these separate from accepted rewrites.
- **Native integration.** Among selected target libraries with Cargo links keys, three are native library bindings, libdeflate-sys, mold-mimalloc-sys and zstd-sys. Rayon is the fourth links declaration. The x86 CPU detector also emits a native link requirement without declaring a links key. The generated LTO helper embeds a native shared library through a nested byte include. Neither case has a portable fallback in the translator. The ARM failure specifically exposes architecture support. Preserve the existing SIMD, allocator and mapping strategies when addressing these gaps.

## First decision on a production path

The [borrowed input experiment](rattle-audit.md#borrowed-input-and-byte-search) exercises Bald’s actual Linux loader from Rattle. The trusted host keeps `LinkStorage` and a stable temporary directory alive. Rattle sees borrowed views with the same starting addresses, reads them concurrently and rejects two clients that outlive a borrow. Six read-only mappings and matching unmaps were observed, alongside the existing small-file path. The optimized byte search has a conditional first-match proof, with glibc trusted. Short searches showed a measurable cost in the isolated loop. The full archive reader, production errors and end-to-end performance still need testing.

- Keep the original file selection, mapping length, demand paging, readahead policy, mapping lifetime, parallel access and cleanup in [map_large](../crates/bald-input-load/src/lib.rs). Bald already measured per-file advice and gating of concurrent maps as slower. Preserve the existing small-file and stream paths. Measure through a real consumer that touches the same bytes, since timing mmap alone omits demand faults.
- Native Rattle offers `map_pages`, `remap_pages` and `unmap_pages` for private anonymous allocations. The [page audit](rattle-integration.md#public-linux-calls-and-libc) records the built-in placement, error and huge-page policies. These operations cannot express Bald’s file offsets, alias mappings or reservation flags.
- The [Linux model](https://github.com/anthropics/rattle/blob/3237c1496/rattle/logic/linux/calls/src/Calls.antt#L531-L544) reserves mmap and munmap for MIR operations, excludes page-management calls and lacks externally shared pages. Calling libc does not extend the model. For input, state the existing assumption that the file stays stable and untruncated through the link. Check whether Rattle can express the resulting ownership, readable extent and lifetime. Audit the lifetime discipline against Bald today and track a consumer proof of no use after release as a potential gain. Writable output needs separate reasoning about exclusive access, disjoint worker ranges, publication, errors and file visibility. A memory safety proof alone cannot establish those file effects.
- Keep an explicit inventory of trusted calls and inspect the emitted .axioms file. A conditional proof about a foreign result does not verify the wrapper, OS behavior or linked executable. Check the [FFI restrictions](https://github.com/anthropics/rattle/blob/3237c1496/rattle/compiler/backend/abi/ffi/README.md#with-a-verdict) before designing the ABI. If the contract cannot soundly describe the operation, document the missing model support instead of assuming away the problem.
- Compare optimized builds with equivalent flags and CPU features on the same host. Alternate paired runs across representative file sizes, many-file loads, warm and cold caches, thread counts, clean links and incremental edits. Check bytes, diagnostics and failure behavior. Record elapsed time distributions, CPU time, peak RSS, page faults, I/O and scaling. Inspect assembly and profiles for hidden copies, boxing, synchronization and missing inlining. Separate retained native work from Rattle work. Measure the affected stage and complete links before accepting integration. Treat inconclusive measurements as open, and reject repeatable regressions even if the average improves.

Measured at Bald `72d252146d`, [Rattle `3237c1496`](https://github.com/anthropics/rattle/tree/3237c1496/rattle), Bazel 9.3.1 on x86-64 Linux. This experiment used the installed community compiler and **trusted precomputed logic and library results**. A compromised archive could invalidate the proofs. Bald targets used normal proof checking. No end-to-end linker, performance or cross-platform claim follows.

## What worked

| Experiment | Result |
| --- | --- |
| Unmodified `bald-arithmetic` and `bald-aarch64-encoding` | Both Bazel library proof builds passed in one 92 s invocation. |
| Generated targets for `bald-elf-x86-64` | Unchanged sources passed a 63 s proof build including `bald-elf-types`, `bald-elf-property-read` and `bald-indexed-names`. This covers relocation names and field widths, not relocation application. |
| `bald-elf-relr` | Failed unchanged. After a manual four-line experiment (since removed), the library and test harness verified and all 13 existing tests ran successfully, including the expected panic for an odd address. |
| Native [word offset](../scripts/rattle/offset/src/lib.rt) | For every u64, proved the total function that masks with 7 gives the remainder modulo 8. Replacing 7 by 3 failed proof checking. |

Times include variable cache state and CPU contention. Library builds checked test code but only the RELR harness executed tests. That historical adaptation moved a compile-time assertion into ordinary code. It is excluded from translator results because it changed when an invalid instantiation would fail.

## Scale and method

The census covers 1,623 Cargo manifests, 3,373 Rust files and 743,890 physical lines under `crates/*/src`, including comments, inline tests and inactive configurations. It excludes vendored code, benches, integration tests outside src and verification tools. The union reachable from the five CLI packages has 1,509 local packages and 680,253 lines. This is a conservative manifest graph including target-specific and optional normal dependencies, excluding dev and build edges. It does not resolve a particular Cargo invocation. The standalone ELF root alone reaches 1,011 local packages and 32 outside dependency names.

The [survey](../scripts/rattle/survey.py) generated interfaces and lowered unchanged .rs libraries to MIR in dependency order, supplying standard library and transitive local interfaces and layout metadata. It uses the Rattle defaults without Cargo features, build scripts, debug-setting replication or test configuration. A pass establishes front-end acceptance for that configuration. Some transitive names may be available that a strict build would hide.

| Group | Attempted | Passed both stages |
| --- | ---: | ---: |
| Libraries without declared normal dependencies | 91 | 75 |
| Libraries unlocked by passing dependencies | 23 | 22 |
| Total | 114 | 97 |

[Per-package results and first errors](../scripts/rattle/probes.csv). Twelve failed at interface generation and five at MIR. Passing packages cover 21,096 lines, **2.8%** of the source census. The 1,509 unprobed packages include 1,406 in the CLI graph. Do not extrapolate the 85% pass rate to them. Four failures involved generic constants. Others included missing process APIs, path prefixes, unsized trait arguments, non-const methods and a missing NonNull conversion in `bald-global-name`. Its raw pointer and separately stored length also need a lifetime and length argument for a proof, beyond fixing the constructor.

## Where the work is

1. **Dependencies and build.** 1,179 packages directly name something outside the set. The common names are anyhow (671), rustc-hash (531), the vendored Rayon fork (399), hashbrown (88), bytemuck (78) and memmap2 (65). Even assuming the first five were free, only 213 packages would have their entire normal dependency graph covered, up from 128. Start from one target and measure which missing API actually blocks it. Cargo feature choices, aliases, generated files, derives and target gates must be modeled explicitly.
2. **Performance primitives.** A text scan flags parallel operations in 694 packages, unsafe constructs in 201, mapping-related text in 94 and architecture-specific operations in 14. These overlap and can include comments and inactive code. Inspect `bald-par`, `bald-bumpalloc`, `bald-output-digest` and `bald-parallel-write` first. Preserve the scheduler, allocator policy, compact layouts, SIMD and streaming stores where used. Reuse existing native components at coarse boundaries when necessary. Check per-thread allocation, nested scheduling, fence semantics and callback costs. A serial implementation, full-file copy or scalar replacement for a vector hot path does not qualify. Where an equivalent implementation proves competitive, keep its measured results and proof boundary explicit.
3. **Host and trust boundary.** The [language limits](https://github.com/anthropics/rattle/blob/3237c1496/rattle/docs/REFERENCE.md#what-is-missing) include no Cargo or build scripts, procedural macros, core::arch, GlobalAlloc, process spawning or general mmap support. Linux x86-64 is the host target. Other object formats can still be data. Calling Rust from Rattle assumes foreign contracts and loses the whole-executable theorem. Exporting a Rattle function to a Rust caller requires an unproved build here. An isolated executable can check algorithms, but process startup or serialization must not replace an in-process production path in the comparison.

## What does native Rattle buy?

[The Rust dialect](https://github.com/anthropics/rattle/blob/3237c1496/rattle/tests/dialect/README.md) desugars before the shared borrow checker, MIR, logic and backend. Successful verification can establish safety while still allowing aborts, nontermination and incorrect output. Overflow in ordinary arithmetic can abort where Bald's optimized Rust wraps. Audit shifts, narrowing casts, address arithmetic, assertions, panics, drop behavior and target-specific branches. Rattle is not an equivalence checker for rustc.

There are three useful choices.

- Keep .rs for unchanged logic. No inline contracts are allowed there.
- Move only selected files to .rt with `#![dialect(Rust)]`. This allows contracts and totality while retaining the dialect's operations. Separate conditional code first, since .rt only supports cfg(test). Mix modules in one crate.
- Use native .rt when stricter arithmetic, explicit truncation, ownership or confinement materially improves the specification. Native syntax alone does not prove linker correctness. A loop may require invariants and termination arguments, and library methods may lack usable specifications.

### Why some helpers use native Rattle

The Rust translator carries a few reviewed support files. It adds a helper when a resolved operation needs one. Rattle checks that source as part of the build. A [slice address](../scripts/rattle/translator/src/slice_start/start.rt) illustrates the choice. It is a generic inline function whose contract preserves the data pointer, provenance, length and shared permissions of the original slice. It takes no element and works on an empty slice.

In [a front-end comparison](../scripts/rattle/translator/audit/name_ptr.py), changing just the helper's dialect to Rust still allowed a byte-slice call. A generic native caller with no `T: Drop` bound then failed. The Rust dialect adds that bound implicitly, and the compiler rejected `?Drop`. The native version accepted that same generic caller. The proof of the existing version and its [optimized read-back test](rattle-audit.md) are separate checks. The current byte caller could use either dialect with suitable proofs.

Other examples include a [one-word callback key](../scripts/rattle/translator/src/callbacks/table.rt), a [two-word raw trait-object pointer](../scripts/rattle/translator/src/raw_views/view.rt) and a [shared library of x86-64 vector operations](../scripts/rattle/translator/src/vectors/registers.rt.in). Their code and specifications live with the translator. None of these helpers calls back into the original Rust package. Actual external calls have to be reviewed separately, including the ABI, ownership and behavior of the foreign implementation.

The [error dependency comparison](rattle-integration.md#error-ownership-and-context) changed one helper at a time. Even after removing the redundant explicit `Drop` bound, the Rust dialect still imposed a bound on the type representing a dynamic trait. Callers failed to type-check. The [SIMD comparison](rattle-integration.md#does-simd-require-native-rattle) went further. The same library proofs passed in both dialects, and all twelve measured functions agreed in disassembly after accounting for the verified source filename. A second client exercising byte shuffles, alignment and permutations found a reason to keep the library native. The 256 specialized functions occupied 24,881 bytes with native `lib.rt` and 42,356 with Rust-dialect `lib.rt`. In two timing runs the Rust-dialect client used 28% and 30% more CPU time on this workload. Native Rattle still used 42–47% more than rustc. The difference depends on the workload. The Rattle operations, contracts and proofs would still be needed with a Rust dialect header.

### The same alignment proof in two dialects

The first [native example](../scripts/rattle/offset/proofs/Lib.antt) proves the eight-byte specialization of `Pow2Alignment::offset`. The [three-way comparison](../scripts/rattle/translator/audit/dialects.py) uses the real transparent struct, derives and the `get`, `new` and `offset` method bodies extracted from [Bald's arithmetic library](../crates/bald-arithmetic/src/lib.rs). It also includes a small client which constructs an alignment and asks for an offset. The client and the contracts are hand-written.

The primary translation target is the Rust dialect. Its ordinary `.rs` files can use the full conditional compilation surface that Rattle understands. A selected function can acquire an explicit contract in a Rust-dialect `.rt` module. The native and Rust-dialect `.rt` versions here have identical code and specifications apart from the dialect attribute. Both proved the following properties under Rattle's normal verdict, including the no-panic and termination requirements of [`#[total]`](https://github.com/anthropics/rattle/blob/3237c1496/rattle/docs/GUIDE.md).

- `new` accepts exactly the powers of two representable in a `u64`, including one and 2⁶³. It stores the original number. `get` returns the stored number.
- For every valid alignment and every `u64` input, masking computes the mathematical remainder.
- The client has no precondition. It returns `None` exactly for invalid alignments and otherwise returns the correct remainder.

Both versions use the same [AnTT mask lemma](../scripts/rattle/translator/audit/dialects/Lib.antt). Native Rattle asks for a bound on subtraction. The Rust dialect desugars the check and requires a proof that the panic branch is unreachable under the contract. Both use positivity of powers of two. Neither needs an assumption about the implementation.

The original Rust library and all three Rattle versions matched on 1,536 boundary inputs. Flipping the low input bit before applying the mask passed the `.rs` verdict and gave 512 incorrect results. The identical edit in each contracted version failed at its return proof. Restoring the correct source reproduced the binary. This comparison covers the extracted methods and that client. It does not establish a general Rust-to-Rattle equivalence theorem or prove all uses of the type in Bald.

For a separate machine-code check the client wrapper is marked `#[inline(never)]` and all three actual library methods keep their original `#[inline(always)]`. The checked executable contains three distinct 32-byte wrappers. All bytes agree, including branch displacements. The faulty plain version has different bytes, while the two contracted versions keep their original bytes. For this calculation there is no code generation advantage to switching dialects or cost to stating the contract.

### Signed pointer distance

A second [comparison](../scripts/rattle/translator/audit/pointer_distance.py) uses the standard `end.offset_from(start)` on raw byte pointers. This call appears in the [automatically translated search library](rattle-integration.md#automated-byte-search). All three wrappers have the same signature, expression and inline policy. Both `.rt` versions specify the result as the signed machine-word difference of the two addresses. The `.rs` form exports the ordinary safety contract. The proof is a separate experiment and adds no translator rule.

The [proof](../scripts/rattle/translator/audit/pointer_distance/Lib.antt.in) uses the standard byte layout, relates both scalar models to the actual argument addresses, invokes the library contract, and shows that division by one preserves either sign. It connects the signed word width to the checked target. Reversing either written postcondition produces one proof error at the return. Restoring the original input reproduced the executable and matching verdict. On the Rust side, both pointers must still belong to the same allocation for the tested offsets. This arithmetic proof cannot establish that for arbitrary callers.

All three versions agreed with Rust on each of 66,049 ordered pairs of endpoints within one 256-byte array, including one-past pointers. Each executable ran twice. The three distinct Rattle bodies were byte-identical, with `sub`, a move of the constant one, a register move, sign extension, signed division and return. Rust used a move, subtraction and return. The extra instruction cost is present in native Rattle too. Supplying the stronger specification did not change the emitted body.

### Further specifications

For RELR, specify that decoding the emitted stream visits every distinct valid sorted site exactly once, no extras, including wrap boundaries. Compare to [Bald's existing loader model](relr-proof.md), which notes some older harnesses were removed. Reuse test vectors and the [Lean reference linker's](lean-linker-roadmap.md) intended observations. Lean proofs do not automatically transfer to AnTT. A later valuable target is cold versus incremental output after an edit.

## Automation and cost

Counting each source file independently with js-tiktoken 1.0.21, o200k_base, gives **7,795,771 input tokens**. A same-sized rewrite would cost about 15.6 million combined input and output tokens on a single pass. At a hypothetical 50–100 output tokens/s, generation alone is 22–43 serial hours. Three full passes would approach 47 million tokens. These are hypothetical scenarios. They omit dependency ports, proof text, context, retries, execution and review. Sending only the changed 10% once would be about 1.56 million combined tokens under the same assumptions. The actual changed fraction is unknown.

**Automate selection and integration now.** [pilot.py](../scripts/rattle/pilot.py) creates simple Bazel packages from manifests and points them at unchanged copies. It rejects unsupported configurations and does not implement Cargo. Use the Rust translator for configuration-aware work. Try syntax-aware edits only after identifying repeated errors. Require a precondition, a regression test and an explicit diagnostic on ambiguity. Avoid regex translation of borrowing, unsafe blocks, parallel loops or casts. Do not generate assumptions to make proofs pass.

**Budget by decision point.** The mapped-file experiment covers storage lifetime, selected error paths and a serial archive consumer. Full link measurements, loader policy coverage and formalizing the foreign contract remain separate tasks. Even ten minutes of manual triage per package across the 1,509-package CLI graph is 252 hours, about six full-time weeks before implementation. At one hour each it is 38 weeks. Shared fixes can amortize that work. Treat a competitive full rewrite as a multi-month research bet with uncertain feasibility.

A two-day codemod breaks even at 64 successful uses saving 15 minutes apiece. Four generic-constant errors alone do not justify a general translator. Track human minutes, AI tokens, proof time, failures per distinct construct and affected downstream packages. Keep the Rust baseline until the selected slice matches the corpus, catches deliberately wrong results and has measured performance.

## Reproduce

Run with Python 3.11+ and the configured Rattle checkout. Its user.bazelrc controls the precomputed results. To check upstream proofs locally use checked=off in that checkout. The survey expects the standard library .rti and .rtc files from an earlier Bazel build.

```sh
export RATTLE_ROOT=/workspace/rattle/rattle
tools=/workspace/bald-rattle/scripts/rattle
cd "$(mktemp -d)"
python "$tools/survey.py"
python "$tools/summary.py"  # writes probes.csv here
python "$tools/pilot.py" bald-arithmetic bald-aarch64-encoding
python "$tools/pilot.py" bald-elf-x86-64
"$tools/translator/run" probe bald-elf-relr  # automatic width specialization
python "$tools/pilot.py"  # native offset
```

The pilot copies packages to fresh temporary paths inside Rattle and removes them afterward. Timings will vary.
