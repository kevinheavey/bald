# Rattle integration experiments

These results use Bald `72d252146d`, Rust 1.100.0 and the stock Rattle checkout at `3237c1496` on x86-64 Linux. See the [checklist](rattle-milestones.md) and [reproduction instructions](../scripts/rattle/translator/README.md#closed-application-checks). The translator and harness are research code in this working tree. Neither a Rust execution nor a Rattle execution discharges a proof obligation.

## Standalone release survey on 29 December 2026

The [repeat audit](../scripts/rattle/translator/audit/repeat.py) ran `probe bald --release` twice with the same translator, separate empty Cargo targets and separate Rattle staging directories. `run-VgdqCy` and `run-gxwVYH` agreed on all 327 generated trees, the normalized reports and the failure classifications. The comparison checks the captured toolchain and source digests. It normalizes temporary paths. This snapshot includes the native compression archives and predates the direct Linux register calls.

| Standalone package outcome | Workspace | Dependencies |
| --- | ---: | ---: |
| Passed Rattle MIR | 149 | 26 |
| Native declarations | 0 | 1 |
| Interface error | 0 | 7 |
| Generated but blocked by a dependency | 130 | 7 |
| Generation failed | 6 | 11 |
| Blocked before generation | 1,216 | 3 |
| Total selected | 1,501 | 55 |

Of 1,556 selected packages, the translator generated 320 and 175 passed MIR. The four gains over `run-ZvX9os` were `libdeflate_sys`, `libdeflater`, `zstd_sys` and `zstd_safe`. All 171 earlier passes held. The remaining seven generated trees are support libraries. The paired run establishes repeatability of a partial translation. Both probes returned failure, the linker remains blocked and this check does not establish any proof verdicts.

The [source inventory](../scripts/rattle/translator/README.md) records 319 `.rs` roots and one Rust-dialect `.rt` root for the `libc` declarations. Inside the generated packages, `bald-global-name` uses one native Rattle module for a slice address and `anyhow` uses two for raw pointers and callback conversion. `anyhow` and `aho_corasick` each contain one Rust-dialect `.rt` module. Of the seven support libraries, six have Rust roots. The seventh is `rt_simd`, with a native Rattle root and one native submodule, used directly by `aho_corasick`, `bytemuck`, `memchr` and `twox_hash`. The file type inventory is independent of the foreign code inventory. In particular, `rt_cpu` has a Rust-dialect root and links a native archive.

## Application survey on 30 December 2026

The release application survey `run-NIlUR2` selected all 1,556 packages. The Rust comparison covered 583,712 concrete code generation records, 141,576 retained bodies and 602,602 references. The projection removed 1,560 records. Deleting unused trait implementations can shift the compiler's numbering of later siblings. The [comparison](../scripts/rattle/translator/src/reach/impl_ids.rs) checked 417 such bodies and 12 additional referenced definitions. Nested guards, constructors and const parameters have to match within their original enclosing implementation, including the source anchors and the path below that implementation.

| Stage reached or reason for stopping | Workspace | Dependencies |
| --- | ---: | ---: |
| Passed Rattle MIR | 289 | 36 |
| Native declarations only | 0 | 1 |
| Interface error | 1 | 4 |
| Generated, dependency failed in Rattle | 2 | 3 |
| Generator error or unsupported Cargo unit | 6 | 10 |
| Blocked before generation | 1,203 | 1 |

All 317 MIR passes from `run-fzshBw` held. The new total is 325. The translator now generates 336 packages, up from 334. The eight additions to the MIR count were `bald-elf-crel`, `bald-elf-replace-arch`, `bald-elf-replace-reloc-aarch64`, `bald-gcc-lto-discovery`, `bald-macho-strtab`, `bald-output-apply-aarch64`, `bald-output-apply-aarch64-rare` and `bald-pe-msvc-dirs`. These checks cover the selected application code. Whole-library compatibility and formal verification remain separate questions.

The full linker remains blocked. The largest overlapping sets of affected packages are `nix` (1,071), `bstr` (1,031), `fearless_simd` (1,011) and `bald-parallel-write` (958). Only 49, 24, 14 and 4 respectively had that package as their only known blocker. A generic constant still blocks `bald-macho-chain-encoding`. Four external interfaces also failed, in `const_oid`, `gimli`, `serde_core` and `typenum`.

All 336 roots used Rattle's Rust dialect. The 335 libraries used `.rs` roots and the `libc` interface used `.rt`. Together they contained 1,884 `.rs` files, three native `.rt` modules and three Rust-dialect `.rt` files, including the `libc` root. Only `anyhow` and `bald-global-name` contained native modules. Of 14 separate support libraries, `rt_simd`, `rt_command` and `rt_process` used native Rattle roots. Eleven used the Rust dialect, including `rt_slice_ptr` with three native modules behind a Rust-dialect `.rt` root. These counts include disabled modules. They do not measure verified functions or executed code.

This survey includes the [allocator-backed slice](#allocator-backed-slice-ownership), [floating-point formatting](#floating-point-formatting), [process command adapter](#isolated-process-requests), [two parallel clients](#bucket-sort-and-elf-replacement) and the five client comparisons below. It also includes command output capture and SDK retries. The later C binding experiments are separate from these survey totals.

A second full release survey, `run-zM78TO`, included the expanded C bindings. It reproduced the Rust counts and the same 325 MIR passes with no losses. The `libc` entry is now a partial binding with 1,036 declarations, 19 direct consumers and one caller through a re-export. It passed the interface and MIR checks separately. The earlier survey stopped `nix` at 60 unsupported uses of `libc`. This one reached generation of `nix` itself, stopping at a function-pointer address conversion. The path and callback changes described below came later.

### Release survey with the Linux system bindings

The next release survey `run-nDpL50` reproduced the Rust comparison above. The generated set reached 349 packages and **331 passed MIR**. All 325 previous passes held. The six additions were `nix`, `bald-atomic-write`, `bald-large-folio-output`, `bald-output-reservation`, `bald-path-exchange` and `bald-process-lifetime`. The separate partial `libc` interface passed its own MIR check and retained 1,036 declarations, 19 direct consumers and one caller through a re-export.

| Stage reached or reason for stopping | Workspace | Dependencies |
| --- | ---: | ---: |
| Passed Rattle MIR | 294 | 37 |
| Partial binding | 0 | 1 |
| Interface error | 2 | 3 |
| Generated, dependency failed in Rattle | 9 | 3 |
| Generator error or unsupported Cargo unit | 16 | 9 |
| Blocked before generation | 1,180 | 2 |

All 349 generated roots still used the Rust dialect. The 348 `.rs` roots and the `libc` dialect `.rt` root contained 1,953 `.rs` files in total, with the same three dialect and three native `.rt` files as before. The 14 support libraries kept their previous root languages. The five live client audits reproduced their expected proof diagnostics, including the refusals at the foreign volatile operations. Reproducing those refusals does not establish a proof.

The largest affected sets now overlap at `bald-thread-reservoir` (1,053), `bstr` (1,031), `fearless_simd` (1,011) and `bald-memory-advice` (983). Only 8, 24, 15 and 4 packages respectively had that package as the only known blocker. The first interface failure is the raw pointer to a shared `dyn Fn` in `Parts`. This snapshot predates the boolean constant and child exit-status changes, allocator archive support and narrower test feature selections. Its registry copy of `ruzstd` lacked the upstream test corpus.

### Release survey with the thread reservoir and JSON parser

Release capture `run-04mSYz` passed stock Rattle MIR for **346 of 1,556 selected Cargo packages**. This keeps all 331 passes from `run-nDpL50`. Of the 346, 161 needed no source edits and 185 used automatic edits. No hand-translated package contributed to the count. The `libc` declaration package is separate. These checks do not establish a runnable linker or verify the generated programs.

| Outcome | Workspace | Dependencies |
| --- | ---: | ---: |
| Passed Rattle MIR | 305 | 41 |
| Partial C bindings | 0 | 1 |
| Interface error | 0 | 3 |
| MIR error | 1 | 0 |
| Generated but blocked in Rattle | 17 | 3 |
| Generation failed or unsupported target | 11 | 6 |
| Blocked before generation | 1,167 | 1 |

The 15 additions include `bald-thread-reservoir`, `bald-input-io`, the Mach-O chain encoder and text stub parser, `serde_core`, `serde_json`, `ruzstd` and `mold_mimalloc_sys`. The last of these checks declarations. Allocator initialization and the worker panic path remain unresolved at runtime. The run compared 583,712 Rust code generation records, 141,567 retained bodies and 602,598 references. It recorded 1,595 removals. The panic inventory found 24 retained references in 11 packages.

The next failure in the worker path was `bald-execution`. On the inline path the result stores the boxed panic from `catch_unwind`. A joined worker returns an error of type `Infallible` in this Rattle dialect. In this run 1,052 packages including the failing package depended on this result, with 18 having no other known blocker. The corresponding counts for `bstr` and `fearless_simd` were 1,031 and 24, and 1,011 and 15. These sets overlap.

### Release survey with execution and file leases

On 31 December, `run-EJhS2w` passed stock Rattle MIR for **363 of 1,556 selected Cargo packages** (23.3%). The survey retained all 346 passes from `run-04mSYz` and added 16 workspace libraries and `gimli`. Among the 363 passes, 161 used unchanged source and 202 used automatic edits. The results include 46 libraries with foreign adaptations. There are no manual translations in this count. A passed MIR check alone does not establish execution, equivalence or a proof.

| Outcome | Workspace | Dependencies |
| --- | ---: | ---: |
| Passed Rattle MIR | 321 | 42 |
| Partial C bindings | 0 | 1 |
| Interface error | 0 | 2 |
| MIR error | 4 | 0 |
| Generated but blocked in Rattle | 8 | 3 |
| Generation failure or unsupported target | 9 | 6 |
| Blocked before generation | 1,159 | 1 |

The release comparison reproduced the previous Rust capture totals of 583,712 code generation records, 141,567 retained bodies, 602,598 references and 1,595 removals. The new passes include `bald-execution`, `bald-background-drop`, `bald-dynamic-library`, `bald-output-lease`, LLVM LTO policy and output, and the Mach-O text stub JSON schema. The full linker remains blocked. The 21 direct failures have overlapping effects. `bstr` affects 1,031 packages, `fearless_simd` affects 1,011 and `bald-memory-advice` affects 983. Their counts as the only known blocker are 42, 15 and 7 respectively. In this snapshot the memory policy's Linux imports translated, but a raw pointer's `wrapping_byte_add` method failed at MIR.

### Release survey with output staging and the Unix jobserver

On 31 December, `run-kvTCUZ` generated 390 packages. **381 of the 1,556 selected packages** passed stock Rattle's MIR check (24.5%). Of these, 161 used unchanged source and 220 used automatic edits. Sixty used foreign adaptations. None required manual source edits. The generated roots include 389 Rust dialect `.rs` libraries and the partial `libc` provider in a Rust dialect `.rt` file. The provider counts separately. The full executable remains blocked.

| Outcome | Workspace | Dependencies |
| --- | ---: | ---: |
| Passed MIR | 339 | 42 |
| Partial C bindings | 0 | 1 |
| Interface error | 0 | 2 |
| MIR error | 2 | 0 |
| Generated but blocked | 0 | 4 |
| Generation failure or unsupported target | 9 | 5 |
| Blocked before generation | 1,151 | 1 |

An intervening run, `run-jIV6zD`, passed only 302 packages. It gained one and lost 62, including dependents of failures. Reconstructing dependency paths for both rustc metadata checks fixed the stale artifacts. The [release comparison](../scripts/rattle/translator/audit/release_delta.py) now reports every lost package and fails on regressions. It matched all 363 passes from `run-EJhS2w` and found 18 additional workspace passes. The source hashes, Cargo units, build directives and Rust comparison totals agreed. Cargo finished the target and host builds of `bald-x86-features` in a different order. The comparison identifies each script by package and target, keeps the order of its directives and reports all six changed stdout digests separately.

The [Linux audit](../scripts/rattle/translator/audit/linux_std.py) again found 232 declarations covering 212 distinct C symbols, with 83 matching public names. Seventeen direct workspace consumers and the one forwarded consumer passed MIR. The [breakdown of actual imports](#which-calls-still-use-libc) was unchanged. Two of the next MIR failures involved a byte-wide volatile store, in the arena stock and output population loops.

These checks used the release graph and independent Rust clients. All eight linked Rattle experiments below ran without a verdict. The observations cover the exercised cases. They leave the unsafe contracts, general concurrency and other inputs open.

| Check | Observed result |
| --- | --- |
| [Memory advice](../scripts/rattle/translator/audit/memory_policy.py) | 19 scenarios and 244 operations per program, including injected errors. |
| [Page reservations](../scripts/rattle/translator/audit/arena_pages.py) | All 512 starting offsets, mapping failure and advice failures matched. |
| [Allocator policy](../scripts/rattle/translator/audit/alloc_pages.py) | The arena limit matched at one, two and four available CPUs. With five CPUs in the affinity mask and a quota of four, Rust selected 32 and Rattle 40. This is a difference in the standard `available_parallelism` implementations. |
| [Streaming output](../scripts/rattle/translator/audit/streaming.py) | The mixed build kept the original Rust AVX-512F kernel. Instruction checks covered the specialized object. The test machine exercised the fallback, including sparse output. |
| [Unix jobserver](../scripts/rattle/translator/audit/jobserver.py) | 24 descriptor cases. The private replacement for cyclic ownership needs separate review of lifetime, atomics and destruction. |
| [Loader replay](../scripts/rattle/translator/audit/loader_replay.py) | 26 cases. Also compared the generated source files of both argument libraries against the rebuilt Cargo output directories. |
| [Veneer routes](../scripts/rattle/translator/audit/veneer_routes.py) | Seven cases twice at each of one, two and four workers. |
| [Output leases](../scripts/rattle/translator/audit/output_lease.py) | Five grants, two busy results, four confirmations and one interruption. |

An additional early [output cleanup](../scripts/rattle/translator/audit/output_cleanup.py) run used the published staging library and 23 dependencies. The normal return, injected mask failure, 16 signal and guard combinations and a fault on a page past the end of a mapped file matched. Both compilers rejected sending or sharing the guard between threads. This earlier run predated the ordinary rename helper required by the current combined audit. The test fault produced a kernel `SIGBUS` in a private child. It did not fill the disk.

### Release survey with the page workers

On 31 December `run-MnuQDG` generated 397 Rust-dialect libraries and a partial set of C bindings. **391 of 1,556 selected packages** passed the stock Rattle MIR check (25.1%). That includes 160 unchanged libraries and 231 with automatic changes. Sixty-nine passing libraries used at least one rule involving foreign code. These counts describe the selected release graph. They do not establish a working linker.

| Outcome | Workspace | Dependencies |
| --- | ---: | ---: |
| Passed MIR | 349 | 42 |
| Partial C bindings | 0 | 1 |
| Interface error | 0 | 2 |
| Generated but blocked | 0 | 4 |
| Generation failure or unsupported target | 6 | 5 |
| Blocked before generation | 1,146 | 1 |

The [comparison](../scripts/rattle/translator/audit/release_delta.py) retained all 381 previous passes. Ten workspace libraries joined them. These were `bald-arena-stock`, `bald-elf-estimate`, `bald-jobserver`, `bald-macho-dylib-retain`, `bald-output-clone`, `bald-output-early-map`, `bald-output-io`, `bald-output-populate`, `bald-output-prepopulate` and `bald-timing`. The unchanged count fell by one because the translator now redirects the ordinary rename in `bald-output-rename` to preserve the Linux syscall.

The 13 direct failures included the binary itself. The largest overlapping groups were still `bstr` (1,031 affected packages), `fearless_simd` (1,011), `bald-parallel-write` (958) and `zlib-rs` (908). Only 52, 28, four and one respectively had each as their sole known blocker. The checks kept the rejection of a missing inline prefetch and the BMI2 requirement inside optimized Adler-32.

The [binding inventory](../scripts/rattle/translator/audit/linux_std.py) found 234 declarations for 214 distinct C symbols, including tests and consumers that failed later. Of those names, 83 appear in Rattle's public Linux module. For the 43 direct workspace dependencies the manifest records 34 consumers requesting declarations, four with a checked inactive dependency and five with no record. Nineteen of the 34 passed MIR. The original-source comparison [below](#which-calls-still-use-libc) measures a different set of imports.

All eight linked checks from the previous release survey ran again. The jobserver passed 24 cases. The arena limit still differed when the affinity mask included five CPUs. The veneer client ran twice without a proof verdict. The application still retains 24 references to panic handling that Rattle cannot preserve on an abort.

#### Ordinary rename, publication and signal handling

The release graph contains nine [ordinary rename call sites](../scripts/rattle/translator/src/rename.rs) across seven workspace libraries. Stock `std::fs::rename` uses `renameat2` with zero flags. This matters when the system rejects that call and Bald recovers from a failed exchange with two ordinary renames. The translator uses Rattle's public Linux `rename` wrapper and converts its return value into a Rust I/O result.

The [rename audit](../scripts/rattle/translator/audit/linux_rename.py) checked 64 helper cases and 47 calls through the generated package. The [proof](../scripts/rattle/translator/src/rename/proofs/Lib.antt) checks path termination and the arguments to the syscall. Five [negative controls](../scripts/rattle/translator/audit/rename_proof.py) failed as required. Kernel and filesystem behavior were observed at runtime.

The [output audit](../scripts/rattle/translator/audit/output_cleanup.py) compared Rust and the generated staging library on 12 publication cases, 21 stale-output cases and 19 cleanup cases. It checked rollback when publishing failed and the 128-entry limit on a directory containing 135 stale files. The signal cases included a real `SIGBUS` with `BUS_ADRERR` from accessing beyond the mapped file in a separate process. The guard rejected both `Send` and `Sync`. Rattle additionally used `O_NOCTTY` when opening files. The staging executable was unproved.

### Release survey with the C stream bindings

The 31 December capture `run-M7yrMg` retained all **391 of 1,556** MIR passes. It generated 398 Rust-dialect libraries and one set of partial C bindings. Of the passing libraries, 349 belonged to the workspace and 42 were external. There were 13 direct failures and 1,151 packages blocked by dependencies.

The [Linux inventory](../scripts/rattle/translator/audit/linux_std.py) found 237 foreign declarations for 217 distinct C symbols, including tests and dependencies. Of those, 83 matched public Linux function names. The 43 direct workspace edges split into 35 recorded consumers, four checked inactive edges and four without records. Nineteen consumers passed MIR. The new record for `bald-arena-core` includes the [C stream pointer](#c-stream-pointers) and pthread functions. The arena still depends on `bald-input-name`, which is blocked.

The [source check](../scripts/rattle/translator/src/script/locations.rs) now compares the actual source files rustc opened in the library and test builds. It can leave a location-sensitive file alone when it stayed byte-identical and neither build opened it. For `bald-subprocess` the report identifies `windows.rs`. The Linux library reached MIR and failed at the two fallback calls that close standard output and error. Both pass an integer to a generic function with an `IntoRawFd` bound. The [Rust dialect's interface](https://github.com/anthropics/rattle/blob/3237c1496/rattle/library/std/src/os/fd.rt#L16-L25) lacks Rust's identity implementation for that integer.

Eleven linked checks ran again, including 20 page worker cases, ordinary renames, publication and cleanup, loader replay, jobserver, leases, memory advice, arena allocation, streaming and veneer routes. The five-CPU affinity discrepancy remained. The streaming client used the original optimized Rust object. The [original-source count](#which-calls-still-use-libc) below also covers packages that could not be translated.

### Compiler checks on the page loops and cyclic ownership

Bald uses both forms of the [volatile byte store](../scripts/rattle/translator/src/byte_store.rs). The [arena](../crates/bald-arena-stock/src/lib.rs) calls `ptr::write_volatile` on each 4 KiB page before publishing the block. The [output worker](../crates/bald-output-populate/src/lib.rs) calls the pointer method on fresh pages, checking for cancellation at 64 KiB intervals. The translator keeps the address calculation and control flow at the call site. Rust resolves both forms against the standard library in the original and rewritten code, including the test configuration.

The Rattle build links a [native Rust function](../scripts/rattle/translator/src/byte_store/host.rs.in) for each such write. The [archive check](../scripts/rattle/translator/src/byte_store/native.rs) requires one volatile byte store in LLVM IR and checks the four bytes of the store and return in the x86-64 object. The same instructions could come from a nonvolatile store, so the check needs both representations. The [linked test](../scripts/rattle/translator/src/byte_store/tests.rs) checked every byte of an 8,193-byte buffer after each of 256 input values. One call per page remains an added cost. The original obligations on pointer validity and exclusive access remain.

On `run-MnuQDG` the [page audit](../scripts/rattle/translator/audit/page_touches.py) used the 24-package dependency graph and checked the store in the archive and linked image. Both programs passed 20 cases across one and four workers. Each 32 MiB block had 8,192 resident, private anonymous pages before the test read the contents. For a reused file the two advice calls covered 262,144 bytes at offset 262,144 and 17 bytes at offset 1,048,576. The client checked holes before reading the bytes, then verified the contents including both nonzero bytes. Cancellation, deferred start and an in-place shrink were exercised. These are unproved Linux observations on 4 KiB pages.

The [cyclic ownership check](../scripts/rattle/translator/compiler/cyclic.rs) accepts `Option::map_or_else` after upgrading a weak handle when both local closure bodies and the result type survive the compiler comparison. A [client](../scripts/rattle/translator/src/cyclic/tests.rs) ran 257 cases, observing a live payload before the final strong owner dropped and an empty result afterwards. The calls ran against Rust and an unproved Rattle executable. The test covers these drop points, with the concurrent lifetime argument still open.

The [iterator check](../scripts/rattle/translator/src/forward/tests.rs) exercised `core::iter::FromFn` across a package boundary. It checked that an unused source remained uncalled, the borrowed slices required four polls and totaled five bytes, and a fold stopped at the first `None`. The generated [forwarding implementation](../scripts/rattle/translator/src/forward/iter.rs.in) selects the ordinary iterator implementation without replacing the user’s closure.

### Error handling, arguments and borrowed lookups

Each client rechecked the captured dependency closure and the original Cargo features and sources. Each ran twice in Rust and twice in Rattle. The two implementations agreed with each other and the expected outputs, including diagnostics. These runs used unproved executables with fallback disabled. The first four depend on `rt_volatile`, whose two unsafe queue operations still prevent a strict verdict. The last uses CPU detection and system allocation helpers that also require foreign contracts.

| Client in `run-NIlUR2` | Checks per run |
| --- | --- |
| [Errors](../scripts/rattle/translator/fixtures/reach/diagnostics.rs) | 12 typed checks, six cause chains and lazy error construction. Two causes have the same message and layout but different types. |
| [Package metadata](../scripts/rattle/translator/fixtures/reach/metadata.rs) | 512 percent escapes, eight malformed encodings, 17 JSON cases and three exact warnings across GNU and LLD policies. |
| [Native program name](../scripts/rattle/translator/fixtures/reach/native_argv.rs) | 12 launches, including direct execution and the dynamic loader's `--argv0`, empty names, non-UTF-8 and long names. |
| [Input selection](../scripts/rattle/translator/audit/input_selection.py) | 54 searches, 162 callback visits and the Wasm parser with 14 operands, six formats and 14 paths. |
| [Debug strings](../scripts/rattle/translator/audit/debug_strings.py) | 8,192 distinct strings, 16,384 lookups and 12,288 appended bytes. |

The [diagnostic comparison](../scripts/rattle/translator/audit/diagnostic_clients.py) also checked the linked getter for `program_invocation_name`. The [Rust control for debug strings](../scripts/rattle/translator/audit/debug_strings.py) builds a private Cargo binary with the workspace's allocator dependency. Selecting just the debug library enables only `alloc` in `allocator-api2`. The release linker also enables `default` and `std`. The audit rejects mismatches in those features, package IDs and original source digests.

### Initialized views, callbacks and mutable jobs

The [borrowed client audit](../scripts/rattle/translator/audit/borrowed_clients.py) validated 32 packages in `run-NIlUR2`. For three libraries it reversed just the new source edits and compared the results with the complete generated roots from `run-fzshBw`. The [client](../scripts/rattle/translator/fixtures/reach/borrowed_clients.rs) ran twice in Rust and twice in unproved Rattle. Both outputs matched the expected results.

| Library | Cases per execution |
| --- | --- |
| `bald-elf-crel` | Three shared compact and full encodings, two oversized inputs, one empty input and eight rejected inputs. |
| `bald-output-apply-aarch64` | 48 branch calls and 16 expected errors in each byte order. |
| `bald-macho-strtab` | Six batches and 1,165 names for each of one, two and four workers. |

The initialization helper has two unanswered proof goals. The scheduler still requires two foreign queue operations and the system allocator has four foreign entries. The audit checks these separately from executable output. The SDK command test also repeated on this survey using the [six Linux simulations](../scripts/rattle/translator/audit/sdk_commands.py). The isolated process test passed all 96 mixed Rust and Rattle cases.

### Using a completed survey for a client

The [client comparison](../scripts/rattle/translator/README.md#checking-a-client-of-the-linker) can use a fully recorded failed survey if every library required by the client passed MIR. In `run-KlvBNi` it selected the ELF record libraries from `run-YMeUr0`. Strict checking still reported 57 errors in `bytemuck`. The [separate execution](../scripts/rattle/translator/audit/packed.py) compared original Rust and generated Rattle twice on 11 layouts, 65,536 symbol records, narrowing failures and relocation errors. The outputs matched with fallback disabled. These executions are unproved and the linker remains blocked.

### Three release clients from one capture

The [combined release check](../scripts/rattle/translator/src/reach/client/release_tests.rs) finished on 30 December 2026. It compared all 1,556 Rust units before and after restricting the selected libraries to the captured application. The comparison retained 141,903 bodies and 603,744 references. It matched 583,712 concrete records and 293 renumbered bodies, and removed 91 records. The separate layout check covered four libraries. Rattle accepted all 28 selected complete libraries at MIR and the partial declaration set for `libc`. Adding the isolated-link test runner brought the MIR count to 29 complete libraries plus the same partial bindings.

The original Rust and unproved native Rattle clients agreed on all three checks.

* The [Mach-O client](../scripts/rattle/translator/fixtures/reach/chain_encoding.rs) joined and split all 4,096 and 2,048 legal stride values for the two formats. It also checked the first rejected values, payload bits and promoted end constants.
* The [isolated request](../scripts/rattle/translator/fixtures/reach/isolated_link.rs) covered success, an ordinary diagnostic, child panic and three invalid environment states. Both executables invoked their own child.
* The [worker client](../scripts/rattle/translator/fixtures/reach/thread_reservoir.rs) checked five serial calls, 256 calls in eight parallel rounds and a worker handoff. It required actual overlap, rejected duplicate indices and verified completion before the next round.

The isolated panic runs in a child process. The [same-process panic difference](#shared-callbacks-in-the-thread-reservoir) still applies to the worker client. This run exercised selected clients and did not link a full Bald executable.

## Bucket sort and ELF replacement

The [parallel client check](../scripts/rattle/translator/audit/parallel_clients.py) used nine release libraries from `run-NIlUR2`, including the application's Rayon fork. It checked the original Cargo dependencies, the generated Bazel dependencies, the sort's four resolved forwarding steps and the ELF callback's field. It also compared the complete two source files against those edits and the expected exports.

The [same client](../scripts/rattle/translator/fixtures/reach/parallel_clients.rs) ran twice on Rust and Rattle, each time with one, two and four workers. All runs matched. Sorting checked 262,144 unique keys and 262,147 entries with repeated keys in stable order. The key callback ran exactly 786,432 times with one worker and 264,192 times with multiple workers. This distinguishes the original parallel sampling and cached decisions from serial execution. The ELF test covered an empty input, cyclic references, 256 objects, 768 demand reads, 960 callback visits and error selection.

The strict dependency check stopped at the two volatile queue calls. The executable check inspected both linked native implementations and the Rattle call adapters. It establishes neither race freedom nor a timing result.

## Input search

The [isolated search test](../scripts/rattle/translator/src/family/tests.rs) reads Bald's original `bald-input-selection` source and leaves out the independent `wasm` submodule for this check. The function bodies for text names, native names and ELF candidate paths are unchanged in the Rust reference. The translator emits two private Rust-dialect modules for `str` and `OsStr`. It specializes the borrowed enum, its method and the private lookup function together. Each specialization matched five typed Rust bodies, including three closures, at MIR optimization levels zero and three. Both enum layouts retained a size of 32 bytes and alignment of eight bytes on this target. The [compiler comparison and limits](../scripts/rattle/translator/README.md#private-functions-over-borrowed-names) cover the Rust rewrite.

The [client](../scripts/rattle/translator/fixtures/reach/input_selection.rs) passed the strict Rattle verdict and matched Rust twice. Each execution checked 54 searches and 162 callback visits. It checks each directory and filename, stops at each possible successful callback in turn and also checks exhausted and empty searches. Cases cover an archive-only preference, shared-then-archive lookup within each directory, exact names, an empty name, embedded NULs and invalid UTF-8. A separate [collection test](../scripts/rattle/translator/src/bulk/collect/tests.rs) passed the strict verdict and matched Rust twice for arrays and vectors of borrowed OS strings.

These tests exercise the search algorithm with callbacks. They make no filesystem calls to discover libraries and establish no timing result. The [complete input-selection comparison](#error-handling-arguments-and-borrowed-lookups) also exercises the Wasm parser and its dependencies in an unproved executable.

## Isolated process requests

The [process command pass](../scripts/rattle/translator/src/command.rs) translated the real `bald_env::isolated::Request::send` method and its caller. Both use the same [Rattle interface](../scripts/rattle/translator/src/command/lib.rt) to Rust's process builder. The Rust host owns the builder, copies argument bytes into it and returns the status through a foreign call. The caller still uses the Rust dialect. The pass also checks the argument position and the callee's parameter declaration across crates.

A focused release capture of `bald-wasm` selected `bald-env` and its seven dependencies. All eight passed Rattle MIR. The comparison covered 516 Cargo units and preserved all 62,418 concrete code generation records. In `bald-env` it removed one unused unsafe wrapper around `std::env::remove_var`. Removing a variable from a child's environment works through the builder. Changing the current process's environment remains unsupported because the Rattle runtime reads a startup copy.

A separate [wait status comparison](../scripts/rattle/translator/src/command/status_tests.rs) ran the original Rust and a native unproved Rattle client. It checked normal completion, exit codes 1, 29 and 101, termination by SIGTERM and a command that could not be started. The host formatted the status and returned an optional code. The transfer to the status handler consumes one handle. A positive loop test creates a fresh status inside the loop. Controls reject a repeated transfer and a result adapter that can change the success value.

The [protocol test](../scripts/rattle/translator/audit/isolated.py) replayed the saved capture and ran again against the full linker survey `run-JHEp99`. The two graphs produced the same `bald-env` library. Each comparison produced 96 matching records. Each parent launched each receiver, including both mixed Rust and Rattle directions. The receiver checked the exact request header, decoded target, worker limit, result path and program name. The parent started with stale settings. The external test read every result file and compared the bytes, including the length and a payload with NUL and invalid UTF-8.

| Variable | Cases |
|---|---|
| Parent and child | Rust and Rust, Rust and Rattle, Rattle and Rust, Rattle and Rattle |
| Target and worker limit | ELF with no limit, Mach-O with 1, COFF with 29, Wasm with the maximum 64-bit value |
| Program name | Absent, empty, non-UTF-8 |
| Result | All 48 combinations matched twice |

The strict check passed for `rt_command`. It leaves the Rust host and operating system trusted. The dependency graph still fails strict verification at the two [foreign queue operations](#crossbeam-in-the-release-linker). The 96 records came from separate runtime builds. The test exercises the isolated request and response protocol without running a link.

### SDK tool lookup

The [environment test](../scripts/rattle/translator/src/reach/environment.rs) used the same eight selected libraries and added `bald-pe-msvc-dirs` as a caller of `bald-env`. It checked the identity, source, profile and features of each shared dependency against the captured application. Both clients share the same translated dispatch modules. The [SDK comparison](../scripts/rattle/translator/audit/sdk_commands.py) checks that the library kept its original logic for trying a command, finding the newest SDK, and retrying on `NotFound`.

The [driver](../scripts/rattle/translator/fixtures/reach/sdk_commands.rs) ran six cases twice each in Rust and Rattle. A local executable took priority. On a missing tool, the fallback selected `10.0.10.0` over `10.0.9.0`, ignoring a five-component version and a nonnumeric directory. It retained an empty argument and a non-UTF-8 argument, used a non-UTF-8 installation path, and reported both streams and a nonzero status. It did not search an older SDK for a missing program. Permission denied and a non-directory path preserved their OS codes. An absent `ProgramFiles(x86)` produced `NotFound` without a raw OS code.

These were Linux runs with a temporary SDK tree and stand-in executables. The original Windows tools were never invoked. The [process interface](../scripts/rattle/translator/src/command/lib.rt) passed strict checking. The full client depends on the same foreign queue operations as the isolated request, so these runtime results remain unproved. The [host](../scripts/rattle/translator/src/command/host.rs) runs Rust’s `Command::output` and transfers both buffers by ownership. Rattle reads their bytes through borrowed slices.

**Unix process replacement.** The [executable comparison](../scripts/rattle/translator/src/command/exec_tests.rs) started disposable Rust and translated programs. Both replaced themselves with `/bin/sh` under the same PID, kept a duplicate of standard output open and passed an alternate program name with a space or a non-UTF-8 byte. A path under `/dev/null` returned `ENOTDIR`. An embedded NUL produced `InvalidInput` without an OS code. The compiler selected the standard Unix extension methods at the real loader's call sites. The run exercised a focused caller and the Rust host on Linux. It did not run the whole loader or prove the process operations.

## Crossbeam in the release linker

**Scope.** Capture `run-CiPYeE` rebuilt Bald under Cargo's locked release graph, with 1,556 units and 583,712 monomorphization records. Removing four items in Utils and five in Epoch excluded, among other things, the Unix scoped-thread handle extension. The before and after check accounted for 78 removed records, 73 renumbered bodies, 141,909 retained bodies and 603,751 references. The restored application builds under Rust's check and both projected libraries reach Rattle MIR. This is evidence about the captured closed application. Exporting the reduced libraries to arbitrary consumers would lose API surface.

**Dispatch.** The [compiler adapter](../scripts/rattle/translator/compiler/storage.rs) asks rustc to evaluate the original private initializer and checks its initialized function pointer, identity, layout and transparent wrapper. The [rewrite](../scripts/rattle/translator/src/storage.rs) gives the static a typed word and projects the original shared reference at resolved uses. It preserves the lock-free assertion, atomic methods and orderings. The client exercises publication, concurrent exchange and final destruction. All three runs (original Rust, generated Rust and exploratory Rattle) observed 42 and dropped 40,001 values. A separate panic control caught the unwind and dropped 40,003 values in Rust. Rattle terminated on SIGILL before the success marker. The original and generated optimized Rust read, write and swap bodies agreed. Rattle used the same single-word MOV, MOV and XCHG accesses with extra address and stack instructions. This check concerns x86-64 only.

**Reclamation.** An independent client held an epoch guard over unlinking 8,193 nodes, checked none were prematurely freed, then checked exactly one destruction per node. The strict builds of both clients fail during theorem checking in Utils and Epoch. The dispatch client also has obligations for typed storage. Independent runtime targets execute only after the harness recognizes a theorem failure. They carry an explicit `.unproved` marker and never replace the strict targets. A full dependency verdict remains open.

**Deque.** A separate capture including Deque (`run-HZzTO3`) encountered a generic allocation layout constant. The [layout pass](../scripts/rattle/translator/src/layout.rs) now recognizes a restricted private pattern, checks nonzero layout evidence and allocation uses and retains the guard in an inline constant function. That capture still failed at raw boxed slice conversions and generic volatile slot access. The comments in 0.8.8 explicitly acknowledge a potential data race. The original scheduler and its synchronization decisions matter to this comparison.

**Automatic translation.** The translator now handles the [boxed slice transfer](../scripts/rattle/translator/src/box_slice.rs) and a separate [volatile access family](../scripts/rattle/translator/src/reach/volatile.rs). A focused release capture of `bald-wasm` included 516 Cargo targets. The compiler observed the concrete function pointer used by the inlined NUL scan and the two-pointer scheduler job in that build. Capturing `bald-par` or `bald-input-name` alone left the utility load unresolved. The focused probe selected seven libraries. Utils, Epoch, Deque, the worker core and Either reached MIR. The iterator library stopped at a required trait method returning `impl Iterator`, blocking `bald-par`.

The queue projection constrains 13 methods leading to a volatile operation, with five direct calls in the scheduler. Rust resolved two pushes, two steals and a pop. Both Rust configurations kept the same bodies after accounting for four allocation label changes in each Deque build. The [native functions](../scripts/rattle/translator/src/volatile/host.rs.in) use volatile Rust operations. The archive check looks for a volatile 128-bit read and two volatile pointer writes in LLVM, then verifies the two machine code bodies. The x86-64 instructions alone cannot identify a volatile operation.

The same automatic worker closure was available in the full release application `run-ujHZFP`. The audit selected just its four libraries from the failed linker survey. It checked the application records, the two-word payload layout, the two foreign operations and the linked code before repeating the workload below.

The [worker client](../scripts/rattle/translator/fixtures/reach/pool.rs) ran twice against the original locked Rust dependencies and twice against those generated libraries with Rattle fallback disabled. Each run executed and dropped 4,096 jobs at each of 1, 2 and 4 workers. The multi-worker cases force a steal. The [audit](../scripts/rattle/translator/audit/volatile_pool.py) checks the native code separately from the same-named Rattle entry stubs. Strict proof checking of the helper stopped at its two unsafe foreign calls. There is no verdict for the client and these tests cannot exclude a data race. Volatile operations supply no synchronization.

The [queue experiment](../scripts/rattle/translator/audit/job_queue.py) applies a separately reviewed patch in scratch space only. It pins the original and generated sources. The captured task contains two pointer words. The patch requires an unsafe representation contract, initializes every slot, and uses release and acquire operations on each word. The original stealing, index validation, CAS and reclamation algorithms still decide ownership. Two atomic words can still be observed separately. Establishing that no mixed observation can ever win ownership needs a memory-model argument, including wraparound, reuse, resize and provenance. This experiment is unsuitable as a general Deque translation.

The test rejects unrelated payloads and exercises owner and thief contention, FIFO and LIFO, batch injection, mismatched words, cancellation and final destruction. A strict build found 40 Deque and six client proof errors in addition to dependency failures. Two quiet runs of the same unproved optimized executable used 24 interleaved samples per workload per run. Values are medians of paired ratios to original Rust, including process setup and teardown.

| Workload | Adapted Rust wall | Rattle wall | Rattle CPU |
| --- | --- | --- | --- |
| Ordered | 0.986 / 0.987 | 0.855 / 0.869 | 0.854 / 0.879 |
| Parallel stress | 1.011 / 0.990 | 0.998 / 0.991 | 0.941 / 1.036 |

This establishes no end-to-end speed improvement. The real native scheduler still uses the original queue.

### Slot reuse and wraparound

The [schedule test](../scripts/rattle/translator/audit/queue_generations.py) suspends a thief after its first or second word load. It runs against disposable copies of the reviewed **Rust** port. The worker repeatedly pops the single job and pushes a new one. It can also replace the buffer through the normal epoch machinery while retaining its capacity. Every job contains two identical pointer tags into static storage. The client never dereferences them. This makes even a torn observation safe to report.

Each run covers 168 combinations of FIFO or LIFO, three steal operations, two pause positions, seven reuse counts from zero to 257, and the two buffer choices. The expected individual outcomes matched twice for each configuration.

| Index and start | Current job | Retry | Mixed words | Old job |
| --- | ---: | ---: | ---: | ---: |
| 64-bit, zero | 14 | 154 | 0 | 0 |
| 64-bit, 31 below signed maximum | 14 | 154 | 0 | 0 |
| 8-bit control, zero | 14 | 140 | 7 | 7 |

After 256 advances in the reduced control, the front index equals its original value again. The compare-and-swap can claim an observation from a previous generation. Replacing the buffer rules out that outcome on most tested paths. The first LIFO batch-and-pop comparison checks only the front. That accounts for the seventh mixed and seventh stale outcome. The experiment demonstrates a failure of an unconditional argument based only on equality of finite counters. It did not produce a failure on 64-bit indices. These forced schedules also add synchronization and cannot exhaust weak memory behavior or prove pointer validity.

## Reviewed native implementations

The [ABI generator](../scripts/rattle/translator/src/bridge/native.rs) matches the shim's private foreign imports to a sibling Rust host, emits rustc assertions for both signatures, and checks named scalar fields, sizes, offsets and alignment of supported C records. An erased owning pointer may stand for one concrete handle per host. Callbacks have a restricted scalar ABI. The build helper checks source, declaration and contract digests, Cargo source inventory, lock file, client, build template, ELF exports and the declared implementation. A pinned review is a record of what was inspected. It supplies no independent endorsement or formal proof of native safety.

The arena client ran the actual forked scheduler and borrowed 42 MiB across 21 worker reservations. Lifetime controls reject replacement and destruction during a live borrow. The discard client used 12 mappings and 21 chunks. Both have conditional MIR verdicts. Their foreign implementations, the Rust shim, allocator, native toolchain and final machine code remain trusted. The harness checks the entire list of assumptions, including the owner destructor when present.

## Calling the GNU C library

The [declaration pass](../scripts/rattle/translator/src/bindings.rs) collects the foreign functions and supporting types that each library and its tests actually use. Its output is a separate, explicitly foreign dependency. No function in the supplier's Rust implementation counts as translated. Ordinary `probe` runs produced the first three clients below. The reservation and file alias clients use selected parts of the production source. The file alias experiment includes the complete release `memmap2` library.

The tests compare three binaries on x86-64 GNU/Linux. They link the original Cargo library, a Rust build using the generated declarations, and the generated Rattle code. Each checks the actual runtime and the ABI against local C headers. The declaration packages passed Rattle's theorem and typing checks. The regular proofs of the callers stopped at unsafe foreign calls. The [runtime harness](../scripts/rattle/translator/audit/gnu_boundary.py) checks those errors and runs separate unproved builds. There is no new trusted contract for a syscall, an ELF read or a format string.

### Public Linux calls and libc

Rattle supplies a Linux system call interface. Bald still needs C bindings for file-backed memory maps, dynamic loading and calls that depend on glibc's behavior. Check the argument requirements, error convention and effects of each call before switching to a Rattle wrapper.

The installed [Linux module](https://github.com/anthropics/rattle/blob/3237c1496/rattle/library/std/src/os/linux.rt) has 292 public functions, including `read`, `openat`, `epoll_wait` and command-specific `fcntl` calls. Its private `raw` module takes pointer arguments. The public functions have their own contracts for slices, flags and buffer sizes. For example, `open` requires `O_NOCTTY`. The [guide](https://github.com/anthropics/rattle/blob/3237c1496/rattle/docs/GUIDE.md#what-is-missing) lists `mmap` as missing. The [upstream libc example](https://github.com/anthropics/rattle/blob/3237c1496/rattle/tests/ffi/libc/src/main.rt) uses explicit C declarations for calls such as `gmtime_r` and `malloc`.

The separate [`os` library](https://github.com/anthropics/rattle/blob/3237c1496/rattle/library/os/src/lib.rt) exposes locks, semaphores and thread-local storage. The public [`os::raw`](https://github.com/anthropics/rattle/blob/3237c1496/rattle/library/std/src/os/raw.rt) module re-exports the C scalar types from `core::ffi`. The private [`llvm_libc` module](https://github.com/anthropics/rattle/blob/3237c1496/rattle/library/std/src/third_party/llvm_libc.rt) supplies error messages.

Native Rattle exposes [`core::operations`](https://github.com/anthropics/rattle/blob/3237c1496/rattle/library/core/src/operations.rt#L81-L92) for anonymous pages. The [page audit](../scripts/rattle/translator/audit/linux_pages.py) checked an ordinary Rust-dialect client calling a [native module](../scripts/rattle/translator/audit/linux_pages.rt) with no C bindings. The same compiler rejected a direct import of `core::operations::map_pages` from a `.rs` client. This unproved run used the stock compiler and prebuilt library.

The three built-ins implement a particular allocation policy. The [runtime](https://github.com/anthropics/rattle/blob/3237c1496/rattle/compiler/backend/runtime/src/pages.rt) chose private, anonymous, read-write memory. The trace showed `MADV_NOHUGEPAGE` at 4 KiB, no initial advice at 512 KiB and `MADV_HUGEPAGE` at 2 MiB. It also issued `MADV_DONTNEED` on the two larger releases. Growth used `mremap` with `MREMAP_MAYMOVE` and preserved the byte written before the call. Injecting `ENOMEM` into `mmap` returned null. The same error on `mremap` left the original page readable and releasable. Injecting `EINVAL` into the first advice call did not prevent growth or release.

Bald still needs explicit bindings for file descriptors and offsets, fixed placement, `MAP_NORESERVE`, page protection, caller-controlled advice and reporting errors from `munmap`. Translating those calls to the allocator operations would change observable behavior.

For release survey `run-nDpL50` the [audit](../scripts/rattle/translator/audit/linux_std.py) counted 229 foreign declarations for 212 distinct C symbols after combining aliases of variadic functions. Of those names, 83 also appear in the public Linux module. These are declaration counts, including tests and consumers that may fail later. The manifest records 16 direct workspace consumers using 18 distinct C symbols and one workspace consumer of three forwarded names. The only exact name match in the direct set is `getrandom`. [Bald's input names](../crates/bald-input-name/src/lib.rs) explicitly retain glibc's vDSO fast path. The Linux implementation issues a system call. The `prctl` variants in Rattle do not include the transparent huge page controls used by [memory advice](../crates/bald-memory-advice/src/lib.rs).

Repeating the audit for `run-04mSYz` found 230 declarations, still 212 distinct symbols and 83 exact name matches. The manifest now lists 30 direct workspace consumers using 19 distinct C symbols. Eight of those consumers passed MIR. Two names match exactly, `getrandom` and `fstat`. The [jobserver](../crates/bald-jobserver-unix/src/lib.rs) passes `MaybeUninit<libc::stat>` through a raw pointer and assumes initialization only on success. Rattle's public `fstat` accepts a mutable byte slice, which requires an initialized buffer. Treating the uninitialized record as such a slice is invalid.

The [loader](../crates/bald-loader-host/src/lib.rs) tests whether `fcntl(fd, F_GETFD) >= 0`. Rattle's `fcntl_getfd` takes the descriptor and command as unsigned arguments. A [Rust/glibc executable](../scripts/rattle/translator/audit/linux_std_host.rs) and an [unproved Rattle executable](../scripts/rattle/translator/audit/linux_std_calls.rs) made the same three calls under `strace`. Both returned zero on the inherited output pipe. Both `F_GETFD` and a one-byte `read` on an invalid descriptor failed with `EBADF`. The C calls returned `-1` and set `errno` to 9. The Linux module returned `-9`. The sign test agrees on these cases. Substituting by name could change checks for `-1`, observable thread-local errors and cancellation behavior. The translator retains the foreign calls.

In `run-EJhS2w`, the [Linux audit](../scripts/rattle/translator/audit/linux_std.py) found 232 foreign declarations covering 212 distinct C symbols, with 83 exact names in the public Linux module. The direct workspace consumers use a much smaller set. Of 21 distinct symbols used by 32 consumers, only `fstat` and `getrandom` matched names. Ten direct consumers passed MIR. The separate consumer using forwarded names also passed. For a bad descriptor the stock Linux wrappers for `read` and the tested `fcntl` operation returned −9, while the glibc versions returned −1 and set `errno` to 9.

The [descriptor comparison](../scripts/rattle/translator/audit/linux_fd.py) called `fcntl_getfl(fd, 3)` and `fstat` directly from the [Rust dialect](../scripts/rattle/translator/audit/linux_fd.rs). Both agreed with glibc and the parent process on flags, device, inode and mode for a regular file and both ends of pipes and FIFOs in blocking and nonblocking modes. The [C control](../scripts/rattle/translator/audit/linux_fd.c) checked the x86-64 Linux record size of 144 bytes and field offsets of 0, 8 and 24. Both calls on an invalid descriptor returned −9 in Rattle and −1 with `errno` 9 in glibc. The caller supplied an initialized byte array. The jobserver still uses its existing uninitialized output and C error handling.

The descriptor executable matched the stock compiler’s verdict with fallback disabled. Rattle’s default tactic discharged the buffer length and command obligations against the [Linux wrappers’ contracts](https://github.com/anthropics/rattle/blob/3237c1496/rattle/library/std/src/os/linux.rt#L3953-L3966). Changing the length to 143 failed the first `fstat` obligation. Passing command 1 (`F_GETFD`) to `fcntl_getfl` failed its `may_pass` obligation. The verdict checks how the client uses the wrappers. The field values, system behavior and agreement with glibc are runtime observations.

### Which calls still use libc

The [Cargo comparison](../scripts/rattle/translator/audit/linux_std.py) follows target units from the release binary and matches by unit identity, including renamed dependencies. In each of `run-nDpL50`, `run-EJhS2w` and `run-kvTCUZ`, **43 workspace packages** had a direct edge to `libc`. The binding manifest recorded imports for 16, 32 and 32 of them respectively. In `run-kvTCUZ`, the 11 missing records covered the binary itself, seven libraries blocked on dependencies and three with rejected bindings. An unchecked edge tells us nothing about which C calls it needs. The next paragraph describes the recorded imports.

In `run-EJhS2w`, 20 of the 32 direct workspace consumers requested functions. The other 12 only used declarations for ten constants and three types. The translator already re-exports Rattle’s `core::ffi::c_int`. The target’s `off_t` and `pid_t` aliases resolve to `i64` and `i32`. These declarations require no C call. The inventory includes failed and test builds as well as passing libraries.

The [original-source audit](../scripts/rattle/translator/audit/linux_imports.py) for `run-M7yrMg` checked all 1,556 release targets against the same Cargo graph. It inspected the original Rust compiler inputs of all **43 workspace packages with direct dependencies**, even where a dependency blocked translation. In the non-test configuration, 22 packages requested functions and 16 requested declarations only. The other five compiled again with their direct metadata withheld. Those were `bald-input-generation-note`, `bald-lto-input-fd`, `bald-macho-incr-image`, `bald-output-clone` and `bald-output-retain`. This count excludes calls made through dependencies and can include code that the linker discards.

In these checks Rust requested **25 distinct C function names**, with two exact name matches in Rattle's public Linux module, `fstat` and `getrandom`. The compiler also recorded 83 integer constant imports across the 43 packages, counting a name once per consumer. The [Linux jobserver](../crates/bald-jobserver-unix/src/lib.rs) uses `F_GETFL`. Its `F_DUPFD_CLOEXEC` call is specific to macOS. The loader uses `F_GETFD`. Rattle exposes both Linux queries by command. Its current public wrappers omit the file lease commands and [the huge-page query](../crates/bald-memory-advice/src/lib.rs) `PR_GET_THP_DISABLE`.

The imports fall into six groups. Even the two name matches deserve separate checks. In addition to the jobserver’s uninitialized buffer, [the input name code](../crates/bald-input-name/src/lib.rs) deliberately calls glibc’s `getrandom` to retain its vDSO path. The public Rattle function issues a Linux syscall.

| Use | Imported symbols | What the stock library covers |
| --- | --- | --- |
| Loading and process startup | `dl_iterate_phdr`, `dladdr`, `dlclose`, `dlerror`, `dlopen`, `dlsym`, `getauxval` | Linux system call wrappers alone cannot provide the dynamic loader's symbol resolution or error state. |
| Descriptors and randomness | `fcntl`, `fstat`, `getrandom` | Several individual operations. Check command availability, initialized storage, error reporting and the vDSO path. |
| Virtual memory | `madvise`, `mmap`, `mprotect`, `mremap`, `munmap` | Native page operations for the allocator's particular anonymous mapping policy. |
| Process and signal control | `prctl`, `sigaction`, `syscall` | Selected `prctl` commands and subscriptions to a limited set of signals. |
| Threads | `pthread_create`, `pthread_join` | The [arena exit path](../crates/bald-arena-core/src/exit.rs) uses pthread handles, a C worker entry and explicit creation errors. |
| C library services | `fflush`, `localtime_r`, `mallopt`, `memchr`, `snprintf` | There is no general Linux syscall counterpart for these library functions. The linker also chooses the GNU byte search and allocator controls deliberately. |

Bald also reaches Linux through higher-level Rust APIs. For example, [the LTO worker](../crates/bald-lto-process/src/lib.rs) uses `UnixStream::pair()` and immediately hands both ends to `File` through `OwnedFd`. That call contributes no name to the direct import count. The [Rust-dialect experiment](../scripts/rattle/translator/audit/linux_socketpair.rs) calls Rattle's [public socketpair wrapper](https://github.com/anthropics/rattle/blob/3237c1496/rattle/library/std/src/os/linux.rt#L2374-L2389) with `AF_UNIX` and `SOCK_STREAM | SOCK_CLOEXEC`. It checks the result before adopting either descriptor. The stock compiler issued a verdict and rejected a seven-byte output buffer and the raw socket type. The verdict covers the caller obligations. Descriptor freshness and ownership at the unsafe handoff still depend on Linux.

The [channel comparison](../scripts/rattle/translator/audit/linux_socketpair.py) checked the original Rust function and the Rattle caller on x86-64 Linux. Both made one atomic close-on-exec request, exchanged binary data in both directions, closed each endpoint once and observed EOF on the peer. With just one free descriptor both reported `EMFILE`. Injecting `EINTR`, `EINVAL`, `ENFILE` and `ENOBUFS` produced matching OS errors without retries. The check ends at the channel. It does not launch the LTO worker or enable a new translator rule.

The [getrandom check](../scripts/rattle/translator/audit/linux_random.py) ran the stock compiler's verdict and a [glibc control](../scripts/rattle/translator/audit/linux_random.c). Four 17-byte requests returned 17 in both programs on Linux 6.18.64 with glibc 2.41. The Rattle wrapper issued four corresponding system calls. Glibc issued none at that size for the successful requests. The trace also saw separate 8-byte and 32-byte requests in the C process. This is consistent with the vDSO fast path. Counts can vary by host. The tracer used raw argument mode and the test did not inspect the returned data.

An invalid flag returned `-22` through Rattle and `-1` with `errno == EINVAL` through glibc. Glibc accepted a zero-length buffer. Rattle rejected that change at the [nonempty buffer requirement](https://github.com/anthropics/rattle/blob/3237c1496/rattle/library/std/src/os/linux.rt#L2584-L2586). The proof checks the calling contract. Return values and kernel calls here are observations.

Rattle's [signal API](https://github.com/anthropics/rattle/blob/3237c1496/rattle/library/std/src/signal.rt#L22-L106) uses a file descriptor to deliver pending signals. A Rust-dialect probe with a stock verdict tried signal numbers 1 through 64. It recognized HUP, INT, QUIT, USR1, USR2, TERM and WINCH. Subscribing to USR1 called `signalfd4` and blocked that signal. Subscribing to USR2 after starting and joining a worker returned `Unsupported`. A separate direct import of `rt_sigprocmask_block` failed because that wrapper is private. The [lease watcher](../crates/bald-output-lease/src/lib.rs) needs thread-directed SIGIO. [Output cleanup](../crates/bald-output-stage/src/cleanup.rs) saves and restores the calling thread's mask and installs handlers including SIGBUS. Neither operation can be replaced by this subscription API.

The public `std::os::linux::signalfd4` wrapper can create a descriptor for a broader range of signals. Its [mask rule](https://github.com/anthropics/rattle/blob/3237c1496/rattle/logic/linux/calls/src/SystemCalls.antt#L168-L190) permits the same seven signals among numbers 1 through 32, plus higher numbers. With fallback disabled, the stock compiler verified callers that requested signal 10 or 40. Both verdict executables opened a descriptor with `SFD_CLOEXEC`. Replacing just the eight mask bytes to request SIGBUS (7) or SIGIO (29) failed the `signalfd4` precondition `may_start`. The caller made no change to the thread mask. Opening a descriptor alone would leave that part of the watcher’s job undone.

### Which dependencies need C code

The [binding audit](../scripts/rattle/translator/audit/binding_usage.py) identifies inactive dependencies and libraries that use only types and constants. When such a library’s tests also call C, the manifest records those additional imports separately. Libraries already calling C still report the union of their ordinary and test imports. The [compiler tests](../scripts/rattle/translator/src/bindings/scalar_tests.rs) withhold the dependency’s metadata when a library appears inactive. The library and test builds must still agree with their original Rust MIR. A separate negative control omits a test-only function. The library succeeds while the test build fails, which prevents that function from being counted as a library call or silently discarded.

The [Linux inventory](../scripts/rattle/translator/audit/linux_std.py), [descriptor](../scripts/rattle/translator/audit/linux_fd.py), [randomness](../scripts/rattle/translator/audit/linux_random.py), [page allocation](../scripts/rattle/translator/audit/linux_pages.py) and [signal](../scripts/rattle/translator/audit/linux_signals.py) checks can be rerun independently. See the [translator guide](../scripts/rattle/translator/README.md) for the toolchain and the distinction between a caller verdict and a runtime observation.

### File leases

The [lease audit](../scripts/rattle/translator/audit/output_lease.py) checked the six-package closure in `run-EJhS2w`, including the GNU runtime hash, `errno` accessor, selected record layout, and all three forms of the `fcntl` call. The stock Rattle Linux module lacks the lease and extended-owner operations used here. The [shared client](../scripts/rattle/translator/fixtures/reach/output_lease.rs) exercised the actual generated caller and an independent Cargo release build. The [syscall traces](../scripts/rattle/translator/audit/lease_trace.py) agreed on five grants, two busy responses, four confirmations and one interruption. The exact balance of confirmations and interruptions can vary with scheduling. This is an unproved runtime comparison and covers the exercised operations only.

### Searches and program headers

The [byte search](../scripts/rattle/translator/audit/platform_search.py) in `bald-byte-search` calls GNU `memchr`. A target configuration difference initially selected the wrong implementation in Rattle. The translator now checks `target_env` with Cargo and rustc, resolves that predicate explicitly and compares both library and test builds. The four measured methods had identical machine instructions in both Rust controls. All three programs matched on 24,578 guard-page cases and 229,376 alignment and byte combinations. The symbol sample contained 1,024 name lengths from a Bald executable. The regular test target still has four diagnostics including a missing test helper.

Each experiment used 12 interleaved samples. Across three runs, median paired Rattle CPU time relative to the original was 1.066–1.088× for the symbol scan, 1.114–1.134× for the serial archive loop and 0.994–1.006× for 65,535-byte names. These numbers measure the GNU routine used by Bald. The separate [SIMD crate experiment](#automated-byte-search) tests code from the Rust `memchr` dependency.

The [build ID reader](../scripts/rattle/translator/audit/platform_id.py) uses `getauxval` and the real `Elf64_Phdr` layout. All eight field offsets, its 56-byte size and its eight-byte alignment matched the headers. Moving `p_memsz` from offset 40 to 41 caused both compilers to reject the package. Each binary read its own ID in 26 images, including three without a build ID.

The [loader client](../scripts/rattle/translator/fixtures/reach/callback_records.rs) called glibc’s `dl_iterate_phdr`, also used by [the waiting parent](../crates/bald-subprocess/src/release.rs). The [C check](../scripts/rattle/translator/fixtures/reach/loader_layout.c) covers the callback signature, all 16 field types and offsets, both alignments, the 64-byte `dl_phdr_info` and the 56-byte `Elf64_Phdr` behind its pointer. Returning 37 stopped iteration after one callback. A second call visited every loaded object, requiring a load segment and checking its memory size against its file size. Rust and unproved Rattle passed twice each. The [generator](../scripts/rattle/translator/compiler/binding_records.rs) rejects cyclic record definitions. The fixture assumes glibc keeps the headers alive during the callback. It makes no changes to the mapped objects.

### Variadic calls

Bald's [plugin formatter](../scripts/rattle/translator/audit/platform_message.py) passes three fixed arguments and eight native words to `snprintf`. The Rust control uses a true variadic declaration. Rattle imports the same symbol with the eight arguments spelled out. The disassembly check follows the five words passed on the stack and the SysV bound on vector registers. The caller source is unchanged. Both its `.rs` and the interface's `.rt` use Rattle's Rust dialect.

All three builds matched 1,037 messages totaling 136,141 bytes, including high bits, widths around the 256-byte buffer and a 65,535-byte result. A separate instrumented run checks the number of invocations and injects failures on the first call and on retry. Two timed runs measured 0.846–0.864× the original CPU time for 150,000 short messages and 0.202× for 5,000 padded messages. These narrow timings include formatting and allocation. They do not establish general plugin performance or the safety of arbitrary format strings.

### C stream pointers

Bald's [arena shutdown](../crates/bald-arena-core/src/exit.rs) flushes Rust's stdout and stderr, then calls `fflush(NULL)` to flush the C streams before publishing the next phase. A flush of a single stream would miss other buffered data.

The [binding reader](../scripts/rattle/translator/compiler/binding_records.rs) now recognizes the private pinning marker used for opaque pointers. It checks the definitions of the marker types, both field offsets, visibility and the compiler layout. The [emitter](../scripts/rattle/translator/src/bindings/declarations/records.rs) keeps the Rust type zero-sized, with alignment one. It gives no size to the underlying C stream. The translator rejects these markers as by-value C fields or storage for a variadic reference.

A [linked test](../scripts/rattle/translator/src/bindings/opaque.rs) checked the [header signatures](../scripts/rattle/translator/fixtures/reach/opaque_streams.c) and ran the same [two-stream client](../scripts/rattle/translator/fixtures/reach/opaque_streams.rs) twice with Rust and twice with the stock Rattle toolchain. Both file sizes started at zero, changed to one and zero after flushing just the first, then to two and two after another write and a flush of all streams. Reading the bytes back preserved zero and 255. Both compilers rejected private-field access and bounds requiring `Send`, `Sync` or `Unpin`.

The original compiler records for 42 direct consumers stayed byte-identical between `run-MnuQDG` and `run-M7yrMg`. Only `bald-arena-core` changed. The unresolved `fflush` import became a C function taking a pointer to an opaque `FILE`. This is evidence about the import and the unproved stream client. It does not by itself establish translation of the whole arena or correctness of libc.

### GNU system calls and opaque pointers

The complete GNU release probe for `getrandom` 0.4.3 (`run-UnZHNy`) passed Rattle MIR for `getrandom` and `cfg-if`. The `libc` package contains just the C interface. The translator preserved the library's dynamic symbol lookup, relaxed atomic pointer cache, system call probe and file fallback. It did not change the process's source of randomness.

- The [module pass](../scripts/rattle/translator/src/resources/modules.rs) moved one function-local module into the referring file. It compared both Rust expansions and complete qualified MIR with the implementation identities tied to their definition hashes.
- Rust-dialect generics carry a `Drop` requirement that the opaque C void type cannot satisfy. The [compiler adapter](../scripts/rattle/translator/compiler/local_impl.rs) found one function-local inherent implementation whose two outside references selected that type. The [translator](../scripts/rattle/translator/src/local_impl.rs) retained the generic struct, all methods and all callers. It specialized just that implementation, changing seven type paths. Rust's original typed MIR instantiated at `c_void` matched the result, including the const constructor, closure and call targets. Both library and test compilations must agree.
- The [slice conversions](../scripts/rattle/translator/src/initialized/views.rs) preserve element count and borrow the original storage. The mutable forms read the length before deriving the writable pointer. The obligation to initialize each element before viewing it as `T` remains with the caller. Controls cover empty, zero-sized, aligned and offset slices.
- The [GNU ABI check](../scripts/rattle/translator/audit/gnu_words.py) compared signatures and layouts with the host C headers. The generated interface admits direct pointers to checked integer records and the exact shared static atomic arguments to the two selected `syscall` signatures. An explicit reborrow on a scratch Rust control accounts for the implicit reborrow when a C variadic argument becomes fixed. Calls in the translated library keep the original shared atomic references.

The ABI client matched two polls, five nonmatching waits, five zero-timeout waits and five wakes at a single aligned atomic address. The order, arguments, errno and return values matched twice each on Cargo, generated Rust and Rattle. Its strict check reported four unsafe foreign calls.

The [API client](../scripts/rattle/translator/audit/getrandom_release.py) exercised 18 lengths from zero to 65,537 bytes with initialized and uninitialized storage, plus the `u32` and `u64` functions. It checked the returned borrow and guard bytes. All 38 calls succeeded twice per engine both natively and under QEMU. On this host glibc can use the vDSO, so native syscall tracing alone misses calls. QEMU observed a single zero-length capability probe, 34 buffer requests and two scalar requests, with the expected sizes, flags and return counts. The checks exclude a separate glibc startup request. They do not compare the random data or assess its quality.

The same [API audit](../scripts/rattle/translator/audit/getrandom_release.py) also exercised the upstream file-fallback switch. Cargo applied `--cfg getrandom_test_linux_fallback` to just the original library, in a private target directory. The generated Rust reference received the same switch. Rattle accepts Cargo features but has no general `--cfg` argument, so the audit materialized the one true `cfg!` expression in a private copy and compared its complete Rust expansion to the switched reference. This change never enters normal translation.

All three binaries ran twice on the host and twice under QEMU in each configuration. With fallback active, QEMU observed the availability probe, a read-only close-on-exec open of `/dev/random`, a successful blocking poll and close, then a single read-only close-on-exec open of `/dev/urandom`. One private futex wake preceded 36 reads through that descriptor. The calls and complete read lengths matched. The audit checks neither entropy quality nor concurrent first-use behavior. It does not simulate a failing kernel probe or a short read.

The test theorem artifact exists. The library theorem failed on exactly eight foreign calls, `read`, `close`, `open`, `poll`, `__errno_location`, `dlsym` and both `syscall` signatures. The runtime comparison used an explicitly unproved target. The pointer and initialization checks supply evidence about behavior on this host, without discharging those contracts.

### Linux records and C unions

The automatic release translation of `linux-raw-sys 0.12.1` passed MIR with Bald's nine selected features. The [translator](../scripts/rattle/translator/src/packed.rs) changed three packed records and ten C unions. It masked one declaration selected only on 32-bit targets. Three signal records needed explicit `Debug` implementations for five optional C callback fields. All of this output uses Rattle's Rust dialect.

The [driver](../scripts/rattle/translator/fixtures/linux_records.rs) contains 24 translated operations. The [audit](../scripts/rattle/translator/audit/linux_records.py) compiled the original release package with Cargo, the edited graph with rustc and the edited graph with Rattle. Each ran twice. The original crate supplied 134 sizes, 134 alignments and 579 public struct field offsets from the ELF and general modules. All 847 values agreed. The two generic bindgen helpers were outside this count.

All three executables matched on 65,536 cases covering event data at eight starting offsets, four-byte-packed filesystem statistics, dynamic ELF entries and userfaultfd messages. Each message check read both a fully initialized remap record and a separate value holding only a four-byte fork member. The client also checked pointer identity and a write through a signal payload, and compared callback formatting with the actual function pointers stored in the record. Reifying the same function name twice can produce different addresses.

A child status inside `siginfo_t` passes through two unions. A full read of either enclosing member could access uninitialized fields. The translator keeps the dereference in the caller's unsafe expression. Five cases initialized just the four status bytes at offset 24. In both optimized binaries this operation compiled to `mov eax,DWORD PTR [rdi+0x18]` followed by `ret`. The event read and write, block count, dynamic value and remap length also matched the Rust control with one memory instruction apiece. These six operations give no timing or complete syscall ABI guarantee.

The package's own test lock supplies the reference types. The compiler identified one size comparison and twelve type equalities. The [test adapter](../scripts/rattle/translator/src/test_scope/checks.rs) kept all thirteen. The exact test module and preceding aliases passed Rattle's theorem check in isolation with the release features. A separate client caught both a changed width and a changed sign at the same width.

The full strict comparison failed. The library and its test configuration each reported 135 diagnostics, including raw-pointer operations. The first 100 diagnostic messages displayed in each were identical. The complete client reported 17. The executable comparison used a separate unproved target. The registry records the changed field API. Checking initialization remains the caller's responsibility. Passing these records by value over a foreign ABI remains blocked.

### Temporary paths

Standalone release run `run-72B5Wk` of `tempfile@3.27.0` passed MIR for all eight libraries. `libc` supplied one set of C declarations. Earlier run `run-QTMLqZ` stopped at the unsized `Deref::Target = Path` after generating the library. The retained `std::io::Write::write_fmt` implementations on `NamedTempFile<F>` and `&NamedTempFile<File>` use distinct receivers, covered by the [writer control](../scripts/rattle/translator/src/forward/tests/references.rs).

The [borrowed view pass](../scripts/rattle/translator/src/dyn_views.rs) now recognizes a standard `Path` or `OsStr` behind a local owner's `Deref` implementation. Rustc resolves the defining crate and type in both configurations. The translator switches to `DerefUnsized<'a>` with the whole borrowed reference as its associated type. The body and the allocation stay in place. A [fixture](../scripts/rattle/translator/fixtures/reach/unsized_path.rs) tried every possible initial byte in an OS string with an invalid UTF-8 suffix. It checked both access paths and pointer identity and passed the strict Rattle test. Mutable references to these targets, explicit trait calls and generic downstream `Deref` obligations remain outside this rule.

The [release audit](../scripts/rattle/translator/audit/temp_paths.py) compared the locked Cargo library and the generated Rattle library twice each. It checked relative and empty paths, missing-file errors, cleanup on drop, keeping a non-UTF-8 path, a failed no-clobber move, replacement and publishing a nested file. Each run left exactly the expected three regular files with distinct paths, contents and 0600 permissions. Both strict `linux-raw-sys` actions still reported 135 diagnostics. The runtime comparison used the unproved executable and did not attempt the client's own verdict.

### Scatter and gather I/O

The [record check](../scripts/rattle/translator/src/bindings/records.rs) selected the locked `libc` package from the release graph for `bald-memory-advice`. The [test client](../scripts/rattle/translator/fixtures/reach/system_records.rs) uses two public data layouts. On this target `iovec` is 16 bytes, with the length at byte 8. `utsname` holds six arrays of 65 signed bytes. The [compiler adapter](../scripts/rattle/translator/compiler/bindings.rs) inspected each declared field. The [binding generator](../scripts/rattle/translator/src/bindings/declarations.rs) calculated the offsets and tail padding independently and checked the original and projected callers.

Both optimized executables passed twice. `readv` filled both buffers and `writev` gathered them in reverse order. A second `readv` updated five bytes of the first buffer and two of the second. `pwritev` wrote at offset 32. A final `writev` used the earlier sequential position. The test checked all 45 bytes, including the unwritten gap and the part of the second buffer left from the first read. It also checked EOF, a bad descriptor and the contents of the `uname` record. These are live foreign calls in an unproved executable.

The same [test client](../scripts/rattle/translator/fixtures/reach/system_records.rs) now checks a `strtol` end pointer, the caller-owned group record and a pointer returned by `getgrgid`. It adds and removes a signal from a local `sigset_t` without changing the process signal mask. `getrusage` writes two nested `timeval` records. The generated declarations preserve private fields and verify the offsets of both inner and outer records. The two executables passed these cases twice.

The [record adapter](../scripts/rattle/translator/compiler/binding_records.rs) preserves private transparent wrappers around `MaybeUninit<T>`. On x86-64 Linux the generated `stat` has size 144 and retains two such fields. The test uses `fstat` on a 20-byte file and reads the initialized metadata. It polls an empty `fd_set` through `select` and sets and reads a process group flag between `posix_spawnattr_init` and `posix_spawnattr_destroy`. This exercises a private integer array whose length is a constant expression and a 336-byte record containing nested signal sets. Both programs passed twice without launching a child. The Rattle build ran without proofs.

The client calls `sysinfo` and reads the identically named 112-byte record. The trailing zero-length field in `siginfo_t` enforces eight-byte alignment. A nonblocking `waitid` exercise passes this record and checks the error on the process’s own PID. The test also compares `statfs64` on an input path with `fstatfs64` on the descriptor, through private function-pointer constants. Both executables passed twice. Stock Rattle rejected a separate attempt to read the private field `stat.__pad0` and a literal construction of the non-exhaustive `open_how`.

### Combined system bindings

The [release feature test](../scripts/rattle/translator/src/bindings/through_tests.rs) selects the same twelve `nix` features as Bald. The original and projected `libc` each yielded 1,085 identical inventory rows in a separate compiler comparison. The inventory includes ten named public exports, one re-export of the dependency root and 120 record trait implementations. Of those implementations, 110 use compiler derives. The remaining ten include manual equality and hashing that skip a field in `sigevent` and access unaligned fields in `epoll_event`.

In a closed test graph the translator checked `nix` and `memmap2` individually, then checked both with one generated `libc`. The library and test checks agreed on the Rust declarations and caller behavior, including 39 variadic calls across 19 signatures in the `nix` library. Rattle accepted the combined provider through MIR. This establishes a partial foreign interface for these consumers. The consumer crates still need their own translation and Rattle checks.

The same release feature test includes `bald-process-lifetime`. Its call to `_exit` goes through `nix::libc` and adds a declaration that neither direct consumer needed. The compiler checked the caller's library and test builds against the resulting Rust projection. Rattle accepted the extended binding through MIR. A separate [subprocess test](../scripts/rattle/translator/src/bindings/forwarded_tests.rs) called the generated `fn _exit(i32) -> !` binding twice in Rust and twice in unproved native Rattle. All four processes exited with status 42.

The [conditional item tests](../scripts/rattle/translator/src/emit/attributes_tests.rs) also exercise the release dependency of `bald-exiting`. The translator made 33 edits to the `nix` copy, including its Cargo unit name, inactive constants and an inactive platform module declaring a union. The macro expansions lost 33 empty statements in each configuration. Those counts measure different things. All remaining expanded tokens matched and the level 1 MIR comparisons passed. A separate small package reached Rattle MIR. These tests cover the configuration edits alone.

The [borrowed receiver test](../scripts/rattle/translator/src/whole_receiver/tests.rs) changed 70 headers in the Linux path API. These include one trait, six implementations, 21 methods and 42 generic functions. The original stack buffer, byte copy and allocation fallback remain in the bodies. Both Rust configurations passed. The five changes to shared closure captures occur in `renameat`, `renameat2`, `linkat`, `symlinkat` and `pivot_root`. A separate library exercised byte slices, `Path` and `PathBuf` from a client at six input lengths from 0 to 4,097 bytes. Original Rust, generated Rust and unproved native Rattle all returned the expected results. This client checks generic dispatch and borrowing. It does not invoke those five system calls.

The same platform test then checked 16 `AsRef<CStr>` bounds and both argument-vector conversions. The [C string client](../scripts/rattle/translator/src/whole_receiver/c_string_tests.rs) checks lengths and pointer identity, including a non-UTF-8 string and both variants of `Cow`. The original Rust client, its generated Rust projection and the unproved native Rattle client passed. The new bound is limited to the supported conversions, so callers providing another implementation need review.

The [C address tests](../scripts/rattle/translator/src/fn_storage/address_tests.rs) checked three signal-handler conversions on the real dependency in both Rust modes. Two targeted a typed raw pointer and one targeted the integer alias `sighandler_t`. An independent client called both a safe and an unsafe C function pointer. Only code that actually invoked a callback needed the C adapter in this experiment. Original Rust, generated Rust and unproved native Rattle all produced 36.

The [enum tests](../scripts/rattle/translator/src/callback_debug/enum_tests.rs) combined three address conversions with the real signal-handler derives in Rust library and test builds. A small independent client exercised four variants in original Rust, generated Rust and unproved native Rattle. It compared the text to each process's own callback addresses and used a custom hasher to check the type, order and values of the writes.

The [callback lifetime tests](../scripts/rattle/translator/src/fn_storage/erased_tests.rs) call through a C pointer twice while a closure borrows a local integer. Original Rust, generated Rust and unproved native Rattle all observed 34 and then 42. The compiler recognized one higher-ranked callback in the real scheduler. The test never spawns a child process.

The extended [release feature test](../scripts/rattle/translator/src/bindings/through_tests.rs) generated the five libraries in dependency order. `bitflags`, `cfg_if`, `memmap2`, `nix` and `bald-process-lifetime` passed Rattle interface and MIR checks. The partial `libc` binding passed separately. Thirty call sites used 13 fixed signatures for the C variadic functions. They comprised 12 `fcntl`, 14 `prctl` and four `syscall` calls. The test replays downstream access through the public module before accepting the plan.

A [runtime client](../scripts/rattle/translator/fixtures/reach/system_paths.rs) called the original Rust and generated native Rattle libraries. It checked the process ID, the result of a read-only `prctl` query across two calls, ordinary paths, non-UTF-8 bytes and an interior NUL. It checked both callback pointer signatures and called an ordinary handler directly. It did not change signal dispositions. The locked `nix` constructor `SigAction::new` leaves the Linux x86-64 `sa_restorer` field without a visible initialization before `assume_init`. This comparison excludes that constructor. It provides no assurance about the safety of that code or a theorem for the unproved executable.

Two [native tests](../scripts/rattle/translator/src/bindings/trait_tests.rs) ran twice each in Rust and unproved Rattle. They checked field order and omission, private padding, packed loads and the handling of absent, present and required C callbacks. They compare formatting and hashing against the field values and code addresses within a process. Addresses can differ between executions. The tests do not establish a formal guarantee about the foreign runtime.

A separate inspection of `nix` 0.32.0 used Bald’s selected Linux features. The number of unsupported entries fell from 105 to 95 with integer arrays, to 85 with additional pointer forms, to 60 with nested records, private fields and pointers returned by foreign calls, and to 32 with private uninitialized storage and evaluated array lengths. Preserving zero-length arrays and non-exhaustive records reduced the count to 28. Two private function constants used only as callees brought it to 26. Retaining eight Rust constant functions brought it to 18. Seven more calls use integer arrays in a C record, leaving 11 unsupported entries. Preserving a packed record and two calls through pointers reduced that to eight. Handling local references in `fcntl` brought it to seven. The fixed callback parameter of `clone` and the nullable callback field in `sigaction` brought it to five. Variadic representation checks for `prctl` and `syscall` left a public re-export and two signal accessors. Recovering both signal accessors from their MIR left public re-exports as the sole refusal category. The [named export check](../scripts/rattle/translator/compiler/binding_exports.rs) then resolved ten exports, including both the function and record named `FileStat` and the otherwise unused `RLIM_INFINITY` constant. Re-exporting the provider module itself remained a separate issue. Replacing a Rust function with a declaration would lose the body. These counts describe a compiler inventory. They do not measure executed calls or a successful translation of `nix`.

For the eight `libc` wait-status functions, the [compiler adapter](../scripts/rattle/translator/compiler/binding_inline.rs) reconstructed the typed integer expressions from the expanded definitions. Regenerating the provider as Rust preserved both runtime and const-evaluation MIR. The [client](../scripts/rattle/translator/fixtures/reach/system_records.rs) exercised two constants and every 16-bit wait-status word. Each run compared 524,288 results, including signal numbers, exit codes and the core-dump bit. Cargo and unproved Rattle agreed twice. Changing the expression or ABI in test copies failed validation. The plan reports this provider as `partial bindings`.

The [array extractor](../scripts/rattle/translator/compiler/binding_arrays.rs) also kept all eight set, clear, test and zero operations on `fd_set` and `cpu_set_t`. The client checked each of the 1,024 bit positions against an independent array of 16 words. It compared the stored words after every insertion, 342 removals and the final reset, and passed standard input to a real `select` call. The original and unproved executables passed twice each. The CPU masks were local test data. The test did not change process affinity. In a separate debug build, unconditionally adding `#![no_std]` removed rustc's null and alignment assertions. The translator now preserves both and rejects a test copy that loses them.

The [packed record client](../scripts/rattle/translator/fixtures/reach/packed_events.rs) created two ready Linux event descriptors. A single `epoll_wait` populated adjacent 12-byte records with alignment one and a 64-bit value at byte four. The test checked both values, changed one registration, removed the other and checked the empty result. It also read and wrote descriptor flags with two different `fcntl` signatures in the same caller. The original and unproved generated programs each passed twice. Separate tests rejected the by-value ABI, changed offsets and an unrelated transparent wrapper.

A [separate client](../scripts/rattle/translator/fixtures/reach/variadic_references.rs) passed a shared lock request and a mutable reply to `fcntl`, a mutable integer to `prctl` and shared and mutable arrays to `syscall`. It acquired and released a read lock on a private regular file, checked a nonconflicting lock query, read the child-subreaper setting and copied two 16-byte inputs containing zero and non-UTF-8 bytes. Rust and unproved Rattle agreed on both inputs. The command-specific pointer contracts remain foreign assumptions.

The same disposable client called `rt_sigprocmask` with a shared borrow of a local integer constant. It read the thread's initial signal mask, added `SIGUSR1` and `SIGUSR2`, checked the old and new masks and restored the initial value. Rust and unproved Rattle agreed. The compiler recorded the 64-bit value 2,560 in both library and test builds. Separate tests rejected a changed constant, a mutable borrow of a constant and macro-generated definitions. The mask in Bald's own cleanup code has value 16,451. This experiment did not install a handler or run the full cleanup path.

The [sibling record test](../scripts/rattle/translator/src/bindings/record_refs.rs) declared the Linux file-owner record and the API in different dependencies. Rust and unproved Rattle used `F_SETOWN_EX` and `F_GETOWN_EX` on a private pipe, checked the returned thread ID and owner kind, then closed the descriptors. Neither client enabled asynchronous signals or leases. The caller kept the original shared and exclusive borrows and checked the two field offsets, eight-byte size and four-byte alignment. Substituting another local of the same type failed the independent Rust comparison. This covers the address conversion in isolation. The kernel contract and linker file-lease policy remain separate questions.

The [callback client](../scripts/rattle/translator/fixtures/reach/callback_records.rs) passed a comparator with context to `qsort_r` and a two-argument comparator to `bsearch`. It checked repeated and extreme values, a missing key and a counter touched from C. The initializer supplied to `pthread_once` ran once over two calls. A read-only `sigaction` query used a 152-byte record with an optional callback at offset 144. The programs left the signal disposition unchanged. Rust and unproved Rattle passed twice each. The variadic `clone` signature had a separate compiler test with no process creation.

The [ABI argument test](../scripts/rattle/translator/fixtures/reach/variadic_words.rs) read a monotonic timestamp into a transparent wrapper through a captured mutable pointer. It also checked a negative file descriptor, then wrote seven bytes containing both NUL and non-UTF-8 values. The descriptor had two transparent integer layers and the length used `NonZeroUsize`. Rust and unproved Rattle each passed twice. The test checks that the kernel populated a valid time and compares the exact output bytes. It makes no latency comparison.

The [signal test](../scripts/rattle/translator/fixtures/reach/union_views.rs) used a single-threaded child process and checked that `waitid` returned its PID and successful exit. It then verified both getters for all 256 exit codes, with a distinct UID between the two fields. Rust and unproved Rattle each passed twice. The [compiler adapter](../scripts/rattle/translator/compiler/binding_views.rs) recovered the 48-byte view inside the 128-byte `siginfo_t` and a 32-byte private union at offset 16. The generated code retains the integer read at offset 0 or 8 within that union, without reading the other fields. These layout and runtime checks do not prove the operating system's initialization contract.

### Direct Linux system calls

The `rustix 1.1.5` release probe `run-bsOQR9` passed MIR for all three packages. The roots for `rustix`, `linux-raw-sys` and `bitflags` use Rattle's Rust dialect. Two generated dependencies illustrate the distinction between source language and foreign code. [`rt_linux`](../scripts/rattle/translator/src/linux.rs) uses a Rust-dialect macro and calls a native archive. [`rt_process`](../scripts/rattle/translator/src/process_handle/lib.rt) uses native Rattle and imports Rust's `Child::id` on a shared reference. Both dependencies passed MIR. Neither requires a compiler change.

The [assembly model](https://github.com/anthropics/rattle/blob/3237c1496/rattle/logic/assembly/README.md) describes computation on inputs. Rattle's `system_call` intrinsics are private to its library. The generator instead recognizes 14 specific register forms on x86-64 Linux. An ABI adapter passes the original register values to the kernel and returns its unmodified result. It preserves the third pointer argument in `rdx`, moves the fourth to `r10` and obtains the syscall number from the stack when there are six arguments. The generator checks the entire routine's machine code. There is a call boundary, and the foreign declaration provides no syscall proof.

The [wrapper comparison](../scripts/rattle/translator/audit/linux_calls.py) exercised each form in the original Rust source, its adjusted Rust control and Rattle twice. The traces and client assertions checked PID queries, a bad descriptor returning −9, sequential and positioned reads across a page boundary, a private mapping of the second page, unmapping at the same address, a write and exit status 73. The private write left the file unchanged. The strict client reported all 14 unsafe foreign calls.

The [public API client](../scripts/rattle/translator/audit/rustix.rs.in) checked the actual translated library against the original release, once pinned to CPU 0 and once to CPU 4. It compared two CPU queries per process, process and thread IDs, exponent formatting, borrowed and owned OS strings, UTF-8, missing files, short reads, EOF and offsets. A caller defining its own `str` still saw the correct literal bytes. Embedded NULs produced `EINVAL` on the path API. A separate invalid literal produced the same panic message on both builds. Rust exited with 101 and Rattle received `SIGILL`.

Rattle accepted the theorem and typing checks on `rt_process`. Its `Child::id` implementation remains a Rust dependency. The helper itself has no tests. A separate consumer checked two actual child IDs before reaping the processes in reverse order. The public client's strict build stopped in `linux-raw-sys`, with 135 diagnostics each in the library and test configuration. The client itself received no verdict. Both executable comparisons used explicitly unproved Rattle builds with fallback disabled. See the [commands and translation checks](../scripts/rattle/translator/README.md#linux-system-calls-and-process-ids).

### Resizing mappings

The [whole release package](../scripts/rattle/translator/audit/memmap.py) for `memmap2` 0.9.11 passed the interface and MIR probes. Bald's lock selects `libc` 0.2.189. The package's own test lock selects 0.2.186. The direct foreign declaration for `mremap` moved from the `linux_l4re_shared` module to `linux`. The [compiler check](../scripts/rattle/translator/src/resolve/bindings/moved.rs) requires identical symbols, signatures, argument types, operands and control flow. It permits a different defining module at that callee position in the comparison between locked releases. It grants no such exception when substituting generated declarations.

Three changes cover the entire library. Select the active GNU environment. Use a mutable slice return coercion where Rust emits the same `DerefMut` call. Read the calling thread's `errno` through the [GNU helper](../scripts/rattle/translator/src/errno/lib.rs). The user-visible error remains an `io::Error` constructed with the original code. Rustc compared the qualified MIR in both library and test mode. All 27 original unit tests passed. Rattle reported nine unsafe foreign functions in the library, one in the helper and 18 missing uses of `tempfile` in the test build. The [C header checks](../scripts/rattle/translator/audit/memmap_abi.py) covered the nine imports, `__errno_location`, 34 integer constants, aliases and `MAP_FAILED`.

Each of the three programs made 14 calls for the anonymous mapping sequence. The [trace check](../scripts/rattle/translator/audit/memmap_trace.py) verified every argument and matched each release to the last live mapping. It injected a distinct error at each of 11 recoverable calls. One real failure also exposed an important precondition. Setting `MADV_RANDOM` on a single interior page split the original mapping into separate kernel regions. On this kernel, trying to grow the whole range returned `EFAULT` in all three programs. Restoring `MADV_NORMAL` allowed the resize to succeed. Both paths check preservation of the original data. Eleven unaligned file lengths exercised 104 operations including growth, shrinkage, copy-on-write isolation and propagation of a shared write. Four concurrent threads checked 49,152 error reads per binary over three runs.

The benchmark makes anonymous mappings, grows each one with `MREMAP_MAYMOVE`, shrinks it in place and unmaps it. With 50,000 cycles per process and 12 interleaved samples, two runs gave median paired CPU ratios of 0.914 and 1.065 for Rattle against Rust. The wall ratios were 0.911 and 1.089. The variation crosses parity. This four-argument call measures resizing. Bald's [fixed-address alias mapping](#fixed-address-file-aliases) supplies a fifth argument.

### Owning mapped memory

The [reservation audit](../scripts/rattle/translator/audit/reservation.py) keeps all of `reservation.rs` and selects its enclosing configuration and arena alignment constant. Rust links the complete release `bald-memory-advice` for the baseline. The one source edit selects the active `cfg_select!` arm for `MAP_NORESERVE`. The [generated proof](../scripts/rattle/translator/src/bindings/Sentinels.antt.in) establishes the address of `MAP_FAILED`. A private change to one less than that address failed theorem checking. Both `mmap` and `munmap` still require contracts.

The traces cover readable and inaccessible reservations, transfer through raw addresses, all 512 page offsets in a 2 MiB alignment and failures including `ENOMEM` and `EINVAL`. The normal and injected traces matched across the three binaries, including the address, order and extent of every release. They contained 3,083 and 3,082 calls respectively. In the 10,000-iteration measurement the median ratio of Rattle to original CPU time was 0.949. This controls the owner in isolation.

### Fixed-address file aliases

The [file alias experiment](../scripts/rattle/translator/audit/alias_mapping.py) combines the entire release `memmap2` library with Bald’s `mapping.rs`, reservation owner, cached page-size function and the parts of `nix` 0.32.0 used to obtain that size and interpret errors. The [selection](../scripts/rattle/translator/src/bindings/alias.rs) checks the Cargo graph and source digests. It leaves the production implementation of the mapping intact. All four users passed MIR. The shared C package has 188 declarations, including 170 integer constants and two signatures for one Linux symbol. Header and assembly checks cover both forms of the call.

The client first shrinks a real file mapping with four arguments to `mremap`. Bald then asks for an alias at a fixed address with five arguments, including a pointer. The only edit to `mapping.rs` changes that callee name. The Rust control re-exports the true variadic function. Rattle imports two fixed signatures, both linked to GNU `mremap`. The compiler checks both versions in normal and test configurations. The plan and `foreign-calls.json` identify the exact site, promoted types, declarations and source digests. Deliberately substituting a different symbol, an altered operand or a regenerated package containing that operand failed the checks.

Each binary [ran 52 cases](../scripts/rattle/translator/audit/alias_trace.py). The 16 shared mappings covered lengths from one byte to 2 MiB plus 23 bytes with both 4 KiB and 12 KiB headers. The alias contents were checked again after unmapping the original. The 16 private mappings failed with `EINVAL`. Twenty injected failures covered the shrink, reservation, alias, header and protection calls. The original and both translated paths silently accepted `mprotect` returning `EACCES`. The successful return in this case is a defect in the original code. The experiment preserves and reports it.

The trace checks matched 128 shared, 112 private and 116 injected-path syscalls per binary. A 17-iteration trace checked another 88 calls with timing arguments. Each timed process shrank the file once, then created, sampled and released 15,000 aliases of the largest file with a one-page header. Three runs of 12 interleaved samples measured paired median Rattle CPU ratios of 0.929, 0.862 and 0.863 relative to the original Rust client. Wall ratios were 0.940, 0.857 and 0.860. The separately compiled Rust control also varied, with CPU ratios of 1.043, 0.953 and 0.993. These are local measurements of the alias loop. The Rattle runtime builds are unproved. There are 17 unsafe foreign call diagnostics across the selected libraries and helper, plus the 18 test diagnostics in `memmap2`.

## Mapped objects and allocation

The [mapping audit](../scripts/rattle/translator/audit/mappings.py) calls the production mapped binary-object path. The diagnostic Rust host uses Bald's allocator and per-link arena storage. Rattle receives borrowed bytes and an owning handle. It checks the mapped representation before and after page discard. Five successful lengths span a single byte to over 2 MiB, including both sides of page boundaries. Negative controls cover zero length, oversized requests, private mappings, misalignment and a missing file. The five reviewed symbols are load, status, view, discard and destruction.

For each object, the trace matches the original shared view, reservation, fixed alias remap, header page, read-only protection, discard and unmapping by address and extent. The host counted 109 allocations, 49 reallocations and 109 frees in this diagnostic workload. These counts exclude Rattle's own heap and other processes. The untraced process also reports CPU, elapsed time, faults and Linux wait4 peak RSS. A small child's high-water mark can include launch overhead from the parent.

| Injected ENOMEM | Production source | Checked research copy |
| --- | --- | --- |
| Reservation, alias remap or header mapping | Reject and release existing ranges | Same |
| Header protection | Returns success with a writable header | Reject and release existing ranges |
| Discard | Returns errno to caller | Same |

The original [mapping code](../crates/bald-input-binary-object/src/mapping.rs) ignores the return from `mprotect`. The [experimental fix](../scripts/rattle/translator/audit/mappings/check-protect.patch) is compiled from a separately pinned copy. The original linker remains unchanged. Both client verdicts have the same five assumptions, which illustrates why the implementation and failure tests matter.

## Using Bald's allocator from Rattle

Bald's actual Bump allocator services the translated encoder, including its result vector. A [Rattle implementation of Allocator](../scripts/rattle/translator/audit/allocator/adapter.rt) delegates four operations to the [Rust host](../scripts/rattle/translator/audit/allocator/host.rs). Both use the same heap within a link. A zero-size request uses a suitably aligned dangling address. Only a valid nonzero layout can reach Rust's allocation functions. A failed resize must leave the previous allocation intact. The diagnostic workload checks zeroes, alignment, contents, successful and failed resize, 70 allocation histories, the location of the resulting storage and 256 cross-thread releases.

The [manual proofs](../scripts/rattle/translator/audit/allocator/proofs/Allocator.antt) establish the four total wrapper methods under contracts on the imports. The [hosted program](../scripts/rattle/translator/audit/allocator_verdict.py) runs the translated library over 4,096 sites, checks the loaded allocator and requires the exact set of four additional assumptions. The host promises termination, the permissions on the live block, address and size constraints, zero initialization on the zeroed path, preservation of the requested prefix on resize, and the right to release storage. The effect specification concerns effects visible to Rattle. The foreign implementation can take locks and make mapping syscalls. The verdict cannot establish those promises about the native allocator or its callers.

### Generic layout queries

Rattle's Rust dialect accepts calls to `size_of`, `align_of` and `Layout::new` in generic functions where the same expression in an associated constant can fail. The [layout translation](../scripts/rattle/translator/src/layout_queries.rs) keeps the expression and the type parameter. It generates a private inline query and resolves each read again. Inherent queries remain `const fn`. Trait defaults may become regular methods only when the trait is private, no implementation overrides the constant and no read needs const evaluation. The compiler checks cover both the library and tests. A pattern, a potentially failing expression or a different resolved operation blocks the rewrite.

Rust rechecked 23 reads in `allocator-api2` 0.2.21 and `hashbrown` 0.15.5. They include the small-allocation capacity, table layout, zero-size detection and cleanup decisions. The [independent client](../scripts/rattle/translator/src/layout_queries/tests.rs) passed the Rattle verdict and matched the original Rust output twice. It checked eight layouts including an over-aligned struct, a zero-sized type and the two sides of the 1,024-byte threshold. Exactly two counted destructors ran.

**Cleanup is a special case.** Rust permits `needs_drop` to return a conservative `true`. On this toolchain Rattle did so for some structs without a destructor, an option, an array and even a zero-length array of a type with a destructor. A caller that prints or returns the boolean can observe a difference. The [compiler check](../scripts/rattle/translator/compiler/layout_cleanup.rs) therefore rejects an exposed value and requires a cleanup use for the same element type. This check identifies the destruction operation. It does not prove that every surrounding loop or erased callback has no other effects. Those paths need client comparisons.

### Allocator-backed slice ownership

The one-shot exit path needs a table that can outlive Bald's own heap. It calls `Box::<[(usize, usize)], _>::try_new_uninit_slice_in` with `std::alloc::System`, leaks the result and copies the entries in one operation. The [fixture](../scripts/rattle/translator/fixtures/reach/slice_owner.rs) uses the same calls alongside a hash table. Removing all boxed APIs or substituting the global allocator would lose this behavior.

The [application pass](../scripts/rattle/translator/src/reach/markers/storage.rs) uses rustc's type identity to find a pointer with an allocator, a transparent non-null wrapper and a marker for the owned value. The planner checks compiler references from every captured unit, concrete instances, exported hooks, tests and the headers of retained implementations. The original and reduced Rust applications must agree on the retained compiler records. A separate [rewrite](../scripts/rattle/translator/src/reach/owned.rs) specializes the pointer, owner, raw buffer and callers together. The element parameter is sized. The pointer still carries the element count. The allocator, fallible construction, manual ownership transfer, slice borrow, destruction and release remain explicit. A third Cargo check compares the actual functions and type arguments that rustc selected.

The [slice copy](../scripts/rattle/translator/src/initialized/write.rs) uses a private Rust extension method so the receiver keeps its two-phase borrow. It views the input as initialized `MaybeUninit<T>` values, calls `copy_from_slice` and borrows the destination as `[T]` only after the copy succeeds. The reference checks cover length mismatch without a partial write, pointer equality, concurrent use of the destination length during argument evaluation, subslices, zero sizes and alignment. Two raw slice constructions in the method still need proofs.

The focused release build translated all five libraries through MIR, including `allocator-api2` 0.2.21 and `hashbrown` 0.15.5 with the x86-64 SSE2 implementation selected. The binary fixture retained 903 Rust bodies and 2,640 references. It removed 285 dormant bodies and retained all 183 concrete records. The original executable and a separate unproved Rattle executable produced the same three lines twice.

| Check | Observed in both programs |
| --- | --- |
| Successful requests | 20 bytes aligned to 4 and 448 bytes aligned to 64. The address was unchanged at release. |
| Failure | The allocator rejected 80 bytes. Array layout overflow returned failure before an allocation attempt. |
| Zero bytes | An empty slice and 123 over-aligned zero-sized elements made no allocation request. Both reached the allocator's zero-size release path. |
| Destruction | Six allocator instances and 5,121 table values were destroyed. The table grew, removed even keys, replaced values, cleared and dropped its last entry. |
| Leaked slices | The duplicate key updated its value to 12, the other entry retained 9, and an empty handoff had length zero. |

The [comparison](../scripts/rattle/translator/audit/slice_owner.py) checks the four known foreign `System` diagnostics before it builds a distinct runtime target. These results cover one closed application and the copied slice path. The provider's omitted methods and general unsized ownership are unavailable. There is no proof of the native allocator, and Bald's multithreaded exit and heap reclamation remain outside this test.

In the full `bald` release capture `run-Rs4IaB`, rustc also checked the two calls in the real `bald-arena-core` consumer. Both the provider and that caller passed the ownership comparison. Rattle accepted `allocator_api2` and `hashbrown` through MIR. Other dependencies still blocked generation of `bald-arena-core`.

### Arena slice pointers

The [automatic pass](../scripts/rattle/translator/src/slice_ptr.rs) retains both words of `NonNull<[T]>`. The [Rattle helper](../scripts/rattle/translator/src/slice_ptr/lib.rt) keeps `NonNull<T>` and the element count. On this target the three forms `Slice<u8>`, `Option<Slice<u8>>` and `Result<Slice<u8>, ()>` each take 16 bytes. That checks internal layout for these cases. It provides no general ABI guarantee. Rust checks use an alias to the original type, and a separate control compiles the executable statements from the actual helper with the Rattle proof clauses removed.

The regular theorem and typing checks passed for the helper (`c149b0948397`). A [caller](../scripts/rattle/translator/audit/slice_contract.rt) received a verdict for rebuilding the pointer from a non-null address and a count, including the pointer model, length and empty flag. The borrowed conversions establish length and preservation of the mutable slice's elements. The unsafe accessors require a valid extent and shared or exclusive permissions for the returned lifetime. The [proof](../scripts/rattle/translator/src/slice_ptr/specs/Lib.antt) relates the pointer model to a data block and handles an empty range without requiring backing elements. It keeps the alignment and non-null requirements. Changing the length postcondition by one and weakening the loan to shared permissions both failed theorem checking in private copies.

The [arena comparison](../scripts/rattle/translator/audit/slice_pointer.py) reads the production `grow_last` and `shrink_last` bodies at run time. It checks address identity, the rounded cursor, prefix contents, zeroed extension, scrubbing and failed growth. Crucially the larger range still comes from the whole block's cursor. It cannot be derived from the pointer restricted to the old allocation. This test supplies a small aligned block and the two cursor cells. It omits mapping and ownership of the block.

The original, rewritten Rust and Rattle programs each matched twice on 3,104 successful growths, 9,312 refusals, 4,288 shrink-then-grow cases and rejection of `usize::MAX`. The generated test library (`256fee192b59`, 21 edits) has six proof diagnostics, including a raw pointer operation and five functions with unanswered goals. Its timing executable is explicitly unproved. No pointer helper call remained in the optimized `extend` wrapper. Both Rust versions had 106 bytes and 32 instructions, Rattle had 183 bytes and 49 instructions including a second panic path.

Each invocation attempted the same transition 12 million times. Rows give median paired CPU ratios against Rust from two runs of 12 interleaved process samples on one CPU, including startup.

| Request from a 32-byte allocation | Rewritten Rust | Rattle |
| --- | ---: | ---: |
| Grow to 56 bytes | 0.994 / 0.991 | 1.059 / 1.050 |
| Refuse a shrink to 31 bytes | 1.002 / 1.013 | 0.802 / 0.841 |
| Refuse 96 bytes in an 80-byte block | 0.987 / 0.994 | 0.966 / 1.000 |

These results concern individual cursor operations. They do not establish throughput of the full allocator.

## Workers and foreign callbacks

The [worker experiment](../scripts/rattle/translator/audit/parallel.py) runs unmodified Bald and Rayon scheduling code on one, two and four workers. It checks worker identities, thread-local state, a forced steal with multiple workers, nested jobs, joins, FIFO scopes, wakeup and shutdown. It exercises Bald's parallel iterators with and without instrumentation. Each run executes 4,096 jobs. A scalar callback on the pool's threads calls the automatically translated RELR encoder. Direct Rust and Rust through the same interface provide controls. All three programs check the same ordered result and the invalid inputs.

Stock Rattle accepts the callback body's theorem. The [strict build](../scripts/rattle/translator/audit/parallel.py) requires the compiler to explain three outstanding issues before running the separate unproved program. A C function pointer lacks a contract, the proof could choose the contract of the scheduling import, and foreign code can call the exported callback. The generated source for the scheduler itself is a separate experiment. The worker run establishes neither a scheduler translation nor a proof of concurrent execution.

Each cell below reports the median of 12 paired measurements against direct Rust. The workload includes startup, pool creation, jobs and shutdown. The last column uses the instrumented version of each program. At four workers, both instrumentation and the producer have measurable costs in this sample. More jobs per batch would be needed to estimate the steady-state cost of one call.

| Workers | Rust callback wall | Rattle callback wall | Rattle callback CPU | Instrumented Rattle wall |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1.019 | 0.915 | 0.913 | 0.992 |
| 2 | 0.948 | 1.020 | 1.010 | 1.018 |
| 4 | 1.009 | 1.121 | 1.069 | 1.174 |

### Shared callbacks in the thread reservoir

Bald's `run_parts` lends workers a callback borrowed from its caller. Rust holds an erased raw trait-object pointer in `Parts.f`. Rattle rejected that field. The [translator](../scripts/rattle/translator/src/shared_callback.rs) keeps the two words in `MaybeUninit` and reborrows them as a shared callable at the unsafe call. The record stayed 64 bytes with alignment 8. Its five field offsets in declaration order were `[16, 24, 0, 32, 56]`. A synthetic record where the same change moved a field failed the layout check. An escaping pointer or an extra test-only invocation also stopped translation.

The [worker client](../scripts/rattle/translator/fixtures/reach/thread_reservoir.rs) exercised the release reservoir with the proposed storage change. The unproved native image ran five serial and 256 concurrent tasks, checked that workers overlapped and handed a worker to a pool. That exercises the normal path. The original unsafe lifetime argument still depends on synchronization and completion.

A forced panic in a separate process exposed a difference in behavior. Rust catches a panic and can propagate it on the caller's thread. In Rattle `catch_unwind` simply calls the closure and `resume_unwind` aborts. In the x86-64 test the process terminated with `SIGILL`. A surrounding process can detect a failed child, but code inside a link cannot rely on unwinding or cleanup during a panic.

The [mixed join tests](../scripts/rattle/translator/src/abort_joins/tests/merge.rs) cover a job that can either store an inline result from `catch_unwind` or return a scoped thread's `join` result. The translator expands the two result aliases to the original boxed panic type and checks identical Rust MIR for this step. A conversion on the worker error arm then keeps the same box in Rust. In Rattle that arm has type `Infallible`. A strict Rattle client returned 13 and 21 from borrowed data on the two paths. Separate Rust tests checked the original allocation after a panic and the destructor of an unjoined job. Rattle's process abort on panic remains a behavior difference.

### Running the customized worker core in Rattle

The [worker-core client](../scripts/rattle/translator/fixtures/reach/pool.rs) and [runner](../scripts/rattle/translator/audit/pool.py) build the customized Rayon core with the reviewed two-word queue. This experiment exercises the scheduler in the Rattle executable. The previous callback experiment left the scheduler in Rust. The compiler also handles a class of Rust return types used around thread failures. The translator checks the original Rust MIR and resolves redundant imports separately for the library and tests. Rattle still aborts on a panic.

The unproved client passed 24 runs. Each run exercises one, two and four workers, checks startup, exit, a nested join, a forced steal on multiple workers, broadcast and FIFO work, and counts 4,096 executions and drops at each size. The strict build reported 68 errors in the worker core alone, including raw pointer operations, static storage and job contracts. These observations establish behavior for the exercised inputs. They do not establish absence of data races or verify the queue.

The [method pass](../scripts/rattle/translator/src/defaults.rs) materializes local defaults for slice and string implementations. Rustc instantiates the original body for the concrete receiver and compares its MIR with the explicit method, including direct closures and promoted constants. A same-named inherent method, even in a closure, can invalidate the comparison. Rust inherits the caller-location attribute from the trait. Duplicating it on the explicit method gives incompatible parameter lists in stock Rattle. Rattle diagnostics can still name different locations. The independent control obtained a strict verdict and matched Rust twice.

### Parallel iterators

The [iterator client](../scripts/rattle/translator/fixtures/reach/iterators.rs) exercises the customized worker core at one, two and four workers. It checks stable, cached-key and unstable sorting on 65,536 elements, mutable and shared chunking, runtime and fixed-width windows, early exit and drops. Unzip must retain both destination addresses. The client also checks ordered collection into strings and a tree set.

**Automatic generation.** Standalone release run `run-ZcMd26` generated all seven libraries in the `bald-par` dependency graph. The translator preserves the original scheduler, collection strategy and user callbacks. The [collection pass](../scripts/rattle/translator/src/bulk.rs) covers ten sites on this graph. It checks the concrete `Extend` implementations selected by rustc, including those created by macros. Ordered-set insertion clones each borrowed element exactly once, including when a type implements `Copy` with an observable custom `Clone`. The [predicate](../scripts/rattle/translator/src/predicate.rs) and [owned delegation](../scripts/rattle/translator/src/cow_owner.rs) passes leave the bodies intact. Standalone generation alone does not supply the application facts needed to check atomic loads and volatile slots.

**Fixed-width windows.** The [predecessor pass](../scripts/rattle/translator/src/reach/widths/predecessor.rs) preserves the positive-width condition and the saturating subtraction. It records the Rust compiler's observed widths and supplies `N - 1` through a private associated constant. The locked application uses no concrete widths. For a new client, the [specialization check](../scripts/rattle/translator/src/reach/widths/client.rs) requires a fresh Rust comparison. In the locked client test Rust observed 1, 2 and 8, and the MIR comparison matched. Zero remains a compilation failure. The new client never alters the published application packages.

**Automatic execution.** The focused `bald-wasm` release survey `run-ac5A2W` checked the actual seven-library closure under `bald-par`. The [independent caller](../scripts/rattle/translator/audit/automatic_iterators.py) produced `run-320MCM`. Rattle accepted all seven libraries through MIR both times. Comparing the package trees accounted for every change. The two copies of `slice/windows.rs` gained exactly three implementations for 1, 2 and 8. The only change in `bald-par` was the label of `rayon`. Replay used the same checked widths while Cargo built the reference from the unmodified packages.

The strict path stopped at the queue's two foreign operations. After confirming both diagnostics and the linked object, the separate unproved run matched the original Rust workload twice with 1, 2 and 4 workers. The checks included stable order, both allocation addresses after unzip, window counts and destruction. This establishes behavior on the tested schedules. It leaves the proof and the queue's race question open.

**Release graph.** The full `bald` survey `run-DRqjs0` supplied the same seven packages to `run-8Xhtgj`. All seven passed the client MIR checks at widths 1, 2 and 8. The original Rust executable and the unproved Rattle executable passed two runs with 65,536 elements at one, two and four workers. Strict execution still stops at the two volatile queue operations. No result here gives the whole linker a verdict.

**Earlier manual experiment.** The [original runner](../scripts/rattle/translator/audit/iterators.py) applied [reviewed edits](../scripts/rattle/translator/audit/parallel) to seven iterator files in scratch space. The locked Rust graph, edited Rust and an unproved Rattle executable all completed 12 runs at each worker count. That earlier Rattle window patch tested zero at runtime. Its results are separate from the automatic translation.

### Parallel writes and publication

The [worker client](../scripts/rattle/translator/fixtures/reach/parallel_write.rs) exercised the original Rust library and a private copy with three translator passes applied. Both used the locked Rayon fork and inline prefetch. With 1, 2 and 4 workers they agreed on page touches, disjoint writes, allocation reuse, ordered moves, exact destruction, one-time initialization and rejection of bad ordinals and lengths. Rust rejected eight invalid clients for each version. Nine [downstream clients](../scripts/rattle/translator/audit/parallel_write.py) also passed on the original Rust libraries.

The [projection](../scripts/rattle/translator/src/cell_union.rs) relies on a closed set of layouts. The measured slot was 32 bytes aligned to 8. Its 8-byte seed and 32-byte value both started at byte zero with alignment 8. The worker test measured this geometry directly. In the veneer client only the merge library observed the slot. Checking just the final caller would miss it.

A [regression test](../scripts/rattle/translator/src/cell_union/tests.rs) exposed a second gap. A library asked for the size of an owner inside a generic function. The caller supplied a type parameter without naming the owner. Looking at source types and instance arguments alone produced an empty record. Collecting rustc layout queries captured the concrete owner in both metadata and linked builds. Changing the seed from `u8` to `u64` then caused the intended refusal. The [comparison](../scripts/rattle/translator/src/compare.rs) checks each rebuilt library as well as the driver. Older reports with layout evidence need a fresh capture.

In the smaller [memory client](../scripts/rattle/translator/fixtures/reach/write_memory.rs), Miri with strict provenance accepted both Rust versions under Stacked Borrows and Tree Borrows. Both models caught the deliberately overlapping writes and unwritten slot. Both versions of the pool client passed AddressSanitizer and ThreadSanitizer at all three widths. The [Loom model](../scripts/rattle/translator/audit/once_publish.py) explored 16 reader runs and 218 contender runs. Five weakened versions failed. This models two threads and substitutes a yield for the futex wait. It leaves scheduler progress, poisoning and unwinding open.

The [Miri control](../scripts/rattle/translator/fixtures/reach/write_memory.rs) also distinguishes the bytes a writer touches from the bytes it borrows. A function receives a mutable slice and another writer changes byte one before the first writer changes byte zero. Passing only byte zero succeeds. Passing the whole allocation fails under both models, even on one thread. Review the whole-buffer calls in [Mach-O relocations](../crates/bald-macho-finish-relocate/src/lib.rs), [optimization hints](../crates/bald-macho-loh/src/lib.rs) and [ELF section writing](../crates/bald-output/src/lib.rs) separately. The worker tests do not establish that those callers meet the exclusive-borrow requirement.

The Mach-O compiler trace identified the two whole-slice callers above and one [range consumer](../crates/bald-macho-link-image/src/lib.rs). Its only direct caller of `prefetch_read` was `bald-input-types`. The [nested client](../scripts/rattle/translator/fixtures/reach/nested_writes.rs) uses a range per leaf, with no mutable borrow held across a split. It checks the guards, every output value, spare capacity and publication on both sides of the split threshold and on 1,048,613 elements. The original Rust client passed twice with and without per-worker counts at 1, 2 and 4 workers.

The [bounded Kani checks](../scripts/rattle/translator/audit/kani_write.py) passed eight runs with 14 coverage witnesses. Each of eight deliberate faults failed its intended assertion. The append proof checks zero through three nonempty runs separately so the pieces allocation has a concrete capacity. Each case checks that the filter retained exactly the expected count. The four cases cover all 64 input-length triples and all orders in which whole disjoint jobs can finish. They do not model interruption inside a job.

The [Z3 checks](../scripts/rattle/translator/audit/write_invariants.py) discharged 43 arithmetic obligations and reproduced 12 counterexamples. The checks assume valid storage and completed joins. One counterexample exposed an unchecked index conversion in the [PDB operation](#a-native-pdb-batch).

See the [reproduction commands and proof boundaries](../scripts/rattle/translator/README.md#parallel-writes-and-publication). The private outlined-hint experiment is separate from release eligibility.

## Processor-specific operations

The [target feature inventory](../scripts/rattle/translator/src/reach/platform.rs) uses compiler observations from the selected release application. A [machine code check](../scripts/rattle/translator/audit/link_isa.py) compares the optimized instructions in native, dynamically linked and statically joined linkers, including inlined sites. The [optimized client](../scripts/rattle/translator/audit/optimized.py) uses eleven native imports. Its direct Rust, Rust adapter, Rattle and reference runs agree for 2,560 ranges, 327,680 digest bytes and 180 copies under each of two dispatch configurations. Masking AVX2 changes the observed features from 247 to 242. Masking the dispatch predicate does not change the minimum ISA of a binary compiled for x86-64-v3. This host cannot test AVX-512 execution. The retained native bodies include vectorized NUL scans, checksums, hashing and copying. Automatic replacement of arbitrary Rust intrinsics is still open.

The [native bodies](../scripts/rattle/translator/audit/optimized/bridge.rs) are identical across the following measurements. Each row gives the median of 12 paired ratios for the optimized harness relative to direct Rust. Both adapters include the cost of the calling code. They do not isolate one instruction or the cost of the callee alone.

| Operation | Bytes | Rust adapter CPU | Rattle CPU | Rattle wall |
| --- | ---: | ---: | ---: | ---: |
| Byte search | 96 | 1.290 | 1.912 | 1.835 |
| NUL search | 96 | 1.529 | 2.131 | 2.017 |
| Name hash | 96 | 1.257 | 2.234 | 2.067 |
| Checksum | 16,384 | 0.982 | 1.133 | 1.105 |
| Record CRC | 19 | 1.012 | 1.216 | 1.170 |
| Record CRC | 16,384 | 1.021 | 1.002 | 0.995 |
| Debugger symbol hash | 96 | 1.059 | 1.104 | 1.069 |
| SHA-256 | 16,384 | 0.989 | 0.982 | 0.991 |
| Chunk digest | 16,384 | 0.995 | 1.063 | 1.068 |
| Ordinary copy | 4,096 | 1.021 | 1.054 | 1.156 |
| Streaming copy | 4,194,367 | 1.009 | 0.965 | 0.928 |

The cost of a call per short name is too high to accept as a general migration strategy. Keep the optimized routines together with the loops that consume them until a measured translation can replace that whole operation.

### Vector representations

The [type inventory](../scripts/rattle/translator/compiler/vectors.rs) resolves x86-64 SIMD definitions and operation references in the pinned core library. The [translator](../scripts/rattle/translator/src/vectors.rs) publishes one native Rattle library shared by consumers. Each Rust type gets a distinct transparent wrapper around a vector with the same lane type and count. Compile-time assertions check size and alignment. A Rust facade re-exports the original definitions and checks the signatures of the supported operations. The compiler compares qualified MIR before and after the import edit in library and test mode. Unknown operations, unsupported lanes, changed library bytes and foreign signatures containing vector types block translation.

The cross-crate test obtained a verdict and matched Rust twice. It uses a trait in one library and a consumer in another. The separate [payload experiment](../scripts/rattle/translator/audit/vector_bits.py) covered 12 vector types and an array of eight 128-bit integer vectors used by Bald. It preserved all bytes, including NaN payloads and signed zero, over 3,354 cases in each of two executions. Fifteen additional cases checked the integer vectors' debug text against Rust. The 13 functions that reinterpret bytes still lack full proofs. These checks concern representation, copying and Rust trait identity. They say nothing about vector arithmetic, register calling conventions across native boundaries or support for half-precision arithmetic.

### Vector operations and instruction width

The [native helper](../scripts/rattle/translator/src/vectors/intrinsics.rs) supplies 26 operations at 128 bits and 31 at 256 bits, including the [word operations](#floating-point-formatting). The target baseline is x86-64 Linux with AVX2, including for an SSE2 input. The helper's theorem passed with the [eight memory wrappers](../scripts/rattle/translator/src/vectors/access.rt.in). Replacing an unaligned store with an aligned one broke the proof. The aligned load uses the same ownership contract as Rattle's `ptr::read`, which returns a value and room for the next store. The unaligned read preserves a share of the bytes. Callers still have to justify pointer validity and alignment. This check does not prove the result of every register operation equivalent to Rust.

With the expanded helper, `run-9YtQjy` generated the five packages selected by `bald-coff-types`. The [register audit](../scripts/rattle/translator/audit/vector_bits.py) checked 12 layouts. A second run changing only the dialect headers passed both helper theorems and reproduced the original 12 optimized arithmetic and search kernels. This dialect experiment compares two ways of compiling the helper. The translated package roots still use Rust compatibility.

The new [byte operation audit](../scripts/rattle/translator/audit/vector_bytes.py) checked the 14 additional operations against Rust x86 intrinsics and independent lane calculations. It crossed all 256 immediate values with 256 input blocks, checked all 52 extraction positions per block and exercised both widths on unaligned data with guard bytes. Both executables produced `458624133` twice. The helper passed strict checking. The client has four functions with open proof goals (`controls`, `extracts`, `move128` and `move256`).

The 256-bit loop contained `vpshufb`, `vpalignr`, `vpsrlw`, `vpunpcklbw` and `vpunpckhbw` on YMM registers in both programs. The 128-bit loop used XMM registers. Rattle's per-block dynamic shuffle needs an index mask and saturating addition for bytes outside 0–15. Rust used `vperm2i128` and `vpermq` for the cross-lane permutations. Rattle combined halves using narrower operations. A separate Rattle function returning an array used two 128-bit shuffles. These observations do not establish equal throughput.

The [byte comparison](../scripts/rattle/translator/audit/vector_ops.py) ran each binary twice. It checked 65,536 byte pairs in every lane of each width, signed comparison and mask bits, aligned and unaligned accesses, and guard bytes. A separate 25,088 scan cases checked reductions and first hits, from empty scans through 1,024 bytes. The combined Rattle test driver has 16 proof errors.

**Packed arithmetic.** The same check in `run-BVEFlp` exercised independent 64-bit lane sums, XOR and unsigned products of the low 32 bits, including overflow, all-zero and all-one inputs. For each width it compared all 256 shuffle and logical shift controls on 256 input blocks with scalar results. Shuffles stay inside each 128-bit part and shifts of 64 or more produce zero. Both optimized binaries passed twice. Both used full-width multiply, shifts and adds with no calls or branches for an eight-lane accumulation. For the shuffle Rust emitted `vpshufd` and Rattle emitted `vpalignr`. The standalone 256-bit mask result below is unchanged.

The translator checks the original intrinsic definition and the compiler-resolved argument at every use in library and test mode. An explicit control in `0..=255` is required. Rust can defer rejecting other values until monomorphization, beyond ordinary MIR checking. The report records both sets of controls. The four generic functions keep an assertion in the helper as well.

| Observation in optimized clients | Rust | Rattle |
| --- | --- | --- |
| 128-bit standalone comparisons | 128-bit masks | 128-bit masks |
| 256-bit standalone comparison pair | 8 instructions with 256-bit masks | 19 instructions with paired 128-bit masks |
| 256-bit scan and first-hit loops | 256-bit masks | 256-bit masks |
| 256-bit store and bitwise operations | 256-bit registers | 256-bit registers |

The [selector](https://github.com/anthropics/rattle/blob/3237c1496/rattle/compiler/backend/codegen/optimizing/x86/select/src/vectors/signs.rt) uses loop depth for byte masks. The translator keeps the full vector operation and reports `review_wide_masks` for these imports. Inspect each final caller before accepting a performance claim. No scalar substitute, target feature emulation or modification of Rattle is involved.

The [control-group experiment](../scripts/rattle/translator/audit/hash_groups.py) compiled the actual selected `hashbrown` tag, bitmask and SSE2 modules. The locked version has 11 calls to nine distinct operations. All 65,536 cases passed twice, including alignment, sentinels and writes around the destination. Both compilers emitted branch-free vector lookup and conversion. Six proof diagnostics remain, and the test excludes the table's allocator.

#### Does SIMD require native Rattle?

The [operation audit](../scripts/rattle/translator/audit/vector_ops.py) used the generated `rt_simd` from the release COFF graph (`run-BVEFlp`). It copied the library and added `#![dialect(Rust)]` to `lib.rt` and `access.rt`. All declarations, inline contracts, proof scripts, build settings and client code were otherwise identical. Both libraries produced theorems. Each client had the same count of 16 unresolved proof diagnostics, so both runtime experiments used separate unproved executables.

Each optimized executable and the Rust control passed the checks twice. These cover 65,536 byte pairs per width and 256 shift and shuffle controls on each of 256 arithmetic blocks per width. All twelve disassembled Rattle functions agreed across the two dialects, including the register widths and instruction operands. Four functions located the client source filename at a different address. The audit accepts that relocation only after finding the exact length-prefixed source path once in `.rodata`. The known split of a 256-bit mask in a leaf function occurred in both dialects. This comparison covers instruction selection in these functions. It does not measure throughput.

The newer [byte-operation client](../scripts/rattle/translator/audit/vector_bytes.py) showed that the dialect can affect code generation. With `run-9YtQjy`, all four combinations of the two headers produced strict library theorems. Every client had the same four unproved functions. All four unproved binaries matched rustc and independent calculations twice.

| Rust-dialect headers | All 256 controls, bytes | 128-bit loop, bytes | 256-bit loop, bytes | Extraction, bytes |
| --- | ---: | ---: | ---: | ---: |
| Neither | 24,881 | 528 | 560 | 3,864 |
| Only `access.rt` | 24,881 | 528 | 560 | 3,864 |
| Only `lib.rt` | 42,356 | 528 | 624 | 3,864 |
| Both | 42,356 | 528 | 624 | 3,864 |

Changing only `access.rt` left all 259 symbol bodies byte-for-byte identical in each pair. With native `lib.rt`, 250 symbols were shorter, seven longer and two the same size as in the Rust dialect. These sizes use the full ELF symbol extents, including embedded constants. Individual instruction addresses can change with the layout. A fixed-path rebuild with the same inputs reproduced both sets of sizes.

The [timing driver](../scripts/rattle/translator/audit/vector_bytes_bench.py) reused the same movement functions and all 256 immediate specializations. Each process ran on one CPU with two unaligned input buffers and a guarded destination. The table gives the paired median of process CPU time ratios over 18 samples per case in each of two runs. Lower is faster. Order rotated and reversed, with one warmup. All programs returned matching checksums. Both Rattle clients had three open proof obligations and ran separately without proofs.

| Operations per iteration | Native over rustc | Rust dialect over rustc | Rust dialect over native |
| --- | ---: | ---: | ---: |
| 128-bit loop, 512 bytes per input | 1.07 / 1.07 | 1.06 / 1.09 | 0.99 / 1.01 |
| 256-bit loop, 512 bytes | 1.08 / 1.10 | 1.20 / 1.21 | 1.12 / 1.12 |
| 128-bit loop, 32 KiB | 0.98 / 1.00 | 1.00 / 1.00 | 0.98 / 1.00 |
| 256-bit loop, 32 KiB | 1.13 / 1.20 | 1.20 / 1.35 | 1.04 / 1.06 |
| 256 distinct controls, 8 KiB | 1.47 / 1.42 | 1.88 / 1.83 | 1.28 / 1.30 |

Both Rattle versions retain full-width hot loops. The native helper has a measurable advantage for some of this code. The 256-control sequence stresses many specialized functions and writes 40 KiB per pass. Its results say little about how often any operation runs in a real link. Other builds were running on the host. Small differences deserve caution.

### Floating-point formatting

On 30 December, `run-W3MTl7` translated the release `zmij@1.0.23` library through MIR. Cargo selected SSE2 and no package features. The generated library keeps a Rust-dialect root and uses the shared native `rt_simd`. The target still requires AVX2. No Rattle source or compiler change was needed.

The translator resolved 27 intrinsic calls and five immediate arguments in each Rust configuration. A private module imported architecture items through a glob alongside its own const function. Only the resolved architecture import changed. The caller kept both `DIV10K_EXP` and `_MM_SHUFFLE(0, 1, 2, 3)`. The [control pass](../scripts/rattle/translator/src/vectors/legacy.rs) preserves these expressions and checks their evaluated values and Rust MIR in both builds.

The [barrier pass](../scripts/rattle/translator/src/linux/barrier.rs) matched four single, empty `inout(reg)` assembly templates on scalar words and thin pointers. Each becomes an assignment from `core::hint::black_box` on the same binding. The selected backend lowers this to an opaque value. This retains a data dependency, with no guarantee about exact registers, compiler memory clobbers or scheduling. It supplies no hardware fence. Actual assembly instructions, additional operands, explicit options and conditional differences between builds stop this rule.

The [integer default pass](../scripts/rattle/translator/src/integer_defaults.rs) moved five expressions from a private trait into each inheriting concrete implementation. The [Rust adapter](../scripts/rattle/translator/compiler/integer_defaults.rs) supplied the defining trait of each projection, including a supertrait. This qualification prevents a concrete type's inherent constants from shadowing the trait. Library and test builds re-evaluated all ten results before and after the change.

| Width | Significand bits | Exponent bits | Exponent mask | Bias | Offset | Values compared |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `f32` | 23 | 8 | 255 | 127 | 150 | 37,888 |
| `f64` | 52 | 11 | 2,047 | 1,023 | 1,075 | 73,728 |

The [formatting audit](../scripts/rattle/translator/audit/float_format.py) exercised all exponent fields, both signs, boundary fractions and 32,768 further bit patterns per width. It checked signed zeros, infinities and NaNs. Exact integer arithmetic checked the rounding interval and ties to even of every finite reference result. The [client](../scripts/rattle/translator/audit/float_format.rs.in) used `format` for all inputs and also `format_finite` for every finite input. Rust and the separately built unproved Rattle program returned identical 2,242,912 bytes on both runs. The normal library check reported 24 errors including raw pointers and constant arguments wider than 32 bits. The test build could not resolve `num_bigint`. These proof and test gaps remain open.

The [word operation audit](../scripts/rattle/translator/audit/vector_words.py) used the same helper from `run-JVeMdG`. It tested high unsigned and low wrapping products, subtraction, 16- and 32-bit left shifts and low 64-bit extraction against x86 intrinsics and scalar calculations. Each run covered 512 input pairs, 36,864 product and difference lanes, 4,718,592 shift lanes and 512 signed extractions. Both implementations agreed twice. The library theorem passed. The raw-pointer test functions `products` and `shifts` needed proofs, so the comparison used a separate unproved client. The high-half operation widens to packed 32-bit products before shifting and packing. The output used vector instructions, including `vpmulld`, `vpmullw` and `vpsubw`. This is a difference in instruction selection from a dedicated packed high-half multiply.

### Prefetch instructions

The [instruction audit](../scripts/rattle/translator/audit/prefetch.py) takes the two x86-64 functions from `bald-parallel-write` and keeps the call to `prefetch_read_at` on a 167-cache-line stride with four steps of lookahead. It changes only the body of `prefetch_t0` in the Rattle build. A [native assembly function](../scripts/rattle/translator/audit/prefetch/helper/src/lib.rt) supplies `prefetcht0 (%rdi)` and `ret` with a [handwritten proof](../scripts/rattle/translator/audit/prefetch/helper/proofs/Lib.antt). The observed machine path is a call in the loop followed by a jump to the assembly. The stock compiler rejects inline annotations on that assembly function.

The strict verdict covers the function's modeled behavior. Cache warming is unobservable in that specification. Removing the hint and keeping just `ret` passed the same proof. A separate unproved build with the original source also emitted just `ret`. Both controls failed the instruction check. The test checks the loop's backward branch, load, lookahead, stride and target of the call, then inspects the actual specification code reached by the executable.

Each series used one warmup and 12 interleaved runs per build on a single CPU. Each result is a whole-process CPU time including initialization. The table gives the range of median paired ratios from two series, relative to inline Rust. Every timed run returned the expected checksum.

| Working set | Steps | Rust with one call per hint | Strict Rattle |
| --- | ---: | ---: | ---: |
| 16 KiB | 33,554,432 | 1.98–2.08× | 2.76–2.85× |
| 4 MiB | 8,388,608 | 1.25–1.33× | 1.57–1.72× |

The stock compiler has a `Prefetch` operation in its interpreter and x86 backend. The standard library at `3237c1496` exposes no corresponding source intrinsic. Declaring `#[intrinsic = "prefetch"]` in a helper fails at the interface check because Rattle reserves these declarations for `core`, `alloc`, `os` and `std`. A `spin_loop` declaration in the same position failed for the same reason. The translator leaves the optimized Rust loop visibly blocked.

The call itself accounts for a substantial cost. Other differences include Rattle's arithmetic checks. These microbenchmarks do not measure linker throughput. The translator stops at the original intrinsic. Reconsider that decision when a supported mechanism can keep the hint in the loop without adding a call for each slot.

### A native PDB batch

The [batch experiment](../scripts/rattle/translator/audit/prefetch_pdb.py) keeps the complete [first-occurrence operation](../crates/bald-pdb-index/src/index.rs) in Rust. The caller lends hashes, record ends, bytes and result space in one call. Only the native side owns the candidate tuples, worker pool and shard tables. It copies the indices into caller storage after the join. Constructing the pool and copying the indices are real costs of this design.

The [caller](../scripts/rattle/translator/fixtures/reach/pdb_batch.rs) checks collisions, empty records, repeated values, lengths around the 16,384-record chunk floor and a final partial chunk. The Rust executable passed twice at 1, 2 and 4 workers. The direct ThinLTO control and the separate native archive kept the four inline T0 hints across three stages, 16, 8 and 4 positions ahead. The final hint skips an empty home slot.

The [arithmetic checks](../scripts/rattle/translator/audit/write_clients.py) assume ordered chunks and valid buffers. They cover candidate indices, order within and across chunks, shard selection, slot capacity, lookahead bounds and probing. They exposed a missing precondition in the Rust operation. At `u32::MAX + 1` candidates the final index collides with the empty sentinel. Beyond that, narrowing to `u32` can send distinct shards to the same output position.

The [experimental fix](../scripts/rattle/translator/audit/prefetch/check-count.patch) checks the count before sharding. In the patched copy the PDB record, name and source-file builders use `try_first_occurrences` to return an error on overflow. The original `first_occurrences` signature remains available and panics on oversized inputs. A boundary test checks the largest permitted count, the first invalid count and `usize::MAX` on the 64-bit target without allocating those inputs. The [patch audit](../scripts/rattle/translator/audit/prefetch_count.py) builds a separate Cargo workspace. The original linker retains the unchecked conversion. The native adapter checks the bound before borrowing caller memory.

### Automated byte search

The full release library of `memchr` 2.8.3 with `alloc`, `default` and `std` reached MIR in `run-00tDhP`. Its root is ordinary `.rs`. The translator selected these transformations from compiler evidence.

* The [CPU pass](../scripts/rattle/translator/src/cpu.rs) checks unsafe Rust functions against the x86-64-v3 baseline. It recognizes SSE2, SSSE3 and AVX2 attributes. In `memchr` there were 47 functions at 35 sites, including two private macro sites. Its four queries call a [cached detector](../scripts/rattle/translator/src/cpu/detect.rs.in). A feature check in only one configuration needs evidence from compiler file inventories or an explicit inline module guard. Declarations shared by both configurations must agree. The two native imports use the pinned Rust standard library's implementation. The [archive check](../scripts/rattle/translator/src/cpu/native.rs) verifies their shared initializer, cache, code bytes, literal pool and relocations before and after extraction.
* The [CPU experiment](../scripts/rattle/translator/audit/cpu.py) on `run-M7nFyH` matched the Rust detector on the host and six emulated CPUs. These included SSSE3 without AVX2 and the converse. Only the native detector and Rust oracle ran on those simulated older machines. The Rattle client ran eleven cases twice, including all nine pairs of return bytes 0, 1 and 2. Each feature crossed the ABI on the first request and used its cache for the next 1,024. Only the byte 1 enables the path. Simultaneous first calls may repeat a query.
* The [function storage pass](../scripts/rattle/translator/src/fn_storage.rs) keeps the atomic pointer slots and their memory orderings. Two macro sites reify 14 conversions with four signatures. The original and transformed Rust MIR must agree on the owner, operand, result type and every other instruction. The comparison accounts for the changed conversion opcode and a one-to-one mapping of compiler allocation identifiers.
* The [storage pass](../scripts/rattle/translator/src/overlap.rs) implements two private Copy unions as aligned uninitialized storage with typed reads and writes. The searcher takes 224 bytes and the prefilter takes 160, each aligned to 32. The pass checked 16 record layouts, reordered five declarations to preserve field offsets, and retained the original order of derived formatting and cloning. It tracked nine constructors and eight reads in both Rust configurations. Generated compile-time assertions check sizes, alignments and offsets. There is no new allocation, tag or runtime validation of the chosen member. The unsafe callers must choose an initialized member.
* The remaining changes include generic vector widths, a borrowed byte view and the vector library above. The translator has no table of search strategies for this dependency.

The [runtime comparison](../scripts/rattle/translator/audit/memchr_release.py) checked 98,355 cases twice in each implementation. These included 24,578 tests next to inaccessible pages, 25,600 alignment cases, 1,520 substring cases and 46,657 calls to Bald's actual COFF export parser. Under QEMU, instruction traces covered the seven forward, reverse and count dispatchers, the vector compare and mask instructions at both widths, and six substring strategies per feature path. Rust ran with and without AVX2. The Rattle test forced each detector result on an AVX2-capable virtual CPU. A real SSE2-only target remains unsupported.

Normal checks reported 42 unanswered goals, 15 functions for which proof generation was unavailable and 11 raw-pointer diagnostics in the library. The detector reports two unproved foreign imports. Thirteen test errors concerned the missing `quickcheck` macro. Only the separate runtime experiments use binaries built without verdicts.

#### Timings for byte search

The [benchmark](../scripts/rattle/translator/audit/memchr_bench.py) compares four optimized programs on one CPU. Each run has 16 interleaved measurements per case after warmup, with checked output from every process. The table gives the median paired CPU ratio to the Cargo reference for two fresh builds. Values above one are slower. The Rust controls use the same rustc options before and after the source edits, retaining Rust's CPU detector and architecture bindings in both.

| Query | Bytes | Original Rust | Rewritten Rust | Rattle |
| --- | ---: | ---: | ---: | ---: |
| COFF export target | 27 | 1.02 / 1.02 | 0.99 / 1.00 | 2.68 / 2.63 |
| One byte | 15 | 1.01 / 1.03 | 1.23 / 1.19 | 0.81 / 0.81 |
| One byte | 4,096 | 1.00 / 1.00 | 1.01 / 0.99 | 1.57 / 1.56 |
| Any of three bytes | 127 | 0.99 / 1.01 | 1.01 / 0.99 | 3.96 / 3.91 |
| Any of three bytes | 4,096 | 1.00 / 1.00 | 1.00 / 1.00 | 1.30 / 1.23 |
| Prepared eight-byte pattern | 64 | 1.00 / 1.00 | 0.99 / 1.01 | 1.12 / 1.13 |
| Construct and find eight-byte pattern | 64 | 1.00 / 1.01 | 1.00 / 0.97 | 0.98 / 0.97 |
| Prepared eight-byte pattern | 4,096 | 0.99 / 1.00 | 1.05 / 1.05 | 1.21 / 1.21 |
| Prepared 40-byte pattern | 4,096 | 1.02 / 1.03 | 0.97 / 1.00 | 0.91 / 0.89 |
| Construct and find 40-byte pattern | 4,096 | 1.00 / 1.01 | 0.99 / 1.03 | 0.87 / 0.87 |

The two largest gaps persisted across runs. The Rattle three-byte dispatcher calls a constructor, copies 192 bytes of search state and divides a pointer difference by one. Rust inlined the work and emitted no division there. The original Rust and rewritten Rust controls stayed close on those cases. The measurements alone cannot separate the compiler's contribution from the vector adapter or the cost of a particular instruction. These are hot-loop tests with fixed inputs. They do not estimate total linker time.

The [placement control](../scripts/rattle/translator/audit/memchr_layout.py) tested the unexpected Rust difference on 15-byte inputs. All 11 Rust binaries had identical 575-byte AVX2 search bodies. With normal linking the original started 32 bytes into a cache line and the rewrite started 48 bytes in. For each source the control also linked the caller at a page boundary and placed the search function at four fixed page offsets. The table shows median CPU nanoseconds per query across 22 interleaved runs of five million queries per build.

| Page offset | Original Rust | Rewritten Rust |
| ---: | ---: | ---: |
| 0 | 11.63 | 11.09 |
| 16 | 12.00 | 11.58 |
| 32 | 11.42 | 11.48 |
| 48 | 13.93 | 13.87 |

The penalty at offset 48 appeared with either source on this machine. Code placement can explain much of the apparent short-input regression. This control says nothing about the larger Rattle differences above.

### Multi-pattern search

`run-r7W5a1` selected the complete release pair `aho-corasick 1.1.5` and `memchr 2.8.3`. Both libraries passed MIR. The larger library has a Rust root, 32 `.rs` files and one Rust-dialect `.rt` module, `util/search.rt`, for range selectors. It shares the processor feature and SIMD helpers with `memchr`.

Three changes matter for the search code.

* A noncontiguous NFA transition stores a byte and two nested state IDs. The [packed ID rule](#private-packed-ids) preserved the nine-byte layout and rewrote 24 reads and 14 writes.
* Six indexing implementations, including four from macro expansions, accept one of three typed IDs. The [indexing rule](#slice-valued-indexing) tracked three replacement lookups in each configuration. The range selector rule checked eight bracket uses in each.
* A successful library MIR check initially hid a consumer error. `find("shehers")` required a generic parameter instantiated with `str`. Returning `Input::new(haystack)` could also fail the borrow check for a slice. The [byte input pass](../scripts/rattle/translator/src/borrow_input.rs) uses a generic reference for three public inputs in the automaton library and seven in `memchr`. It preserves both calls to `as_ref()` in the input constructor. The [small comparison](../scripts/rattle/translator/src/borrow_input/tests.rs) passed strict Rattle verdicts and checked a custom conversion that returns different bytes at successive calls.

The [audit](../scripts/rattle/translator/audit/aho_release.py) compiled the [same client](../scripts/rattle/translator/audit/aho_client.rs.in) with Cargo and stock Rattle. The Rattle build used optimization with fallback disabled and carried an explicit unproved marker. Both binaries produced the same 1,950,850 bytes twice. Each line also matched a [scalar oracle](../scripts/rattle/translator/audit/aho_cases.py) that enumerates byte offsets and implements the requested tie-breaking rules.

| Result checked per run | Count |
| --- | ---: |
| First match inside a bounded span, anchored or unanchored | 12,672 |
| Non-overlapping match sequence | 6,336 |
| Overlapping match sequence | 2,112 |
| Exact replacement bytes | 6,336 |
| Packed search match sequence | 1,056 |
| Total | 28,512 |

The checks cover both NFA representations, DFA, all three match policies, ASCII folding, disabled and enabled prefilters, duplicate patterns, binary bytes, empty haystacks and a 258-pattern case. The packed tests request Rabin–Karp and three Teddy variants, SSSE3, AVX2 slim and AVX2 fat. Each Teddy variant receives inputs on both sides of its minimum length. The client also checks the original addresses after returning a view of a string or byte slice. Bald's [symbol matcher](../crates/bald-symbol-pattern/src/set.rs) uses this packed API. These results cover the search libraries, with the complete caller still dependent on the other crates in its graph.

An earlier full `aho-corasick` proof attempt was interrupted as the disk filled. The repeatable audit checks the required detector first. Both foreign-call obligations remain open. It reports no search-library verdict. In `run-SKxq6C`, the standalone `memchr` package had the same digest as the dependency here. Its [client](../scripts/rattle/translator/audit/memchr_client.rs) passed the 98,355 checks twice with added pointer and length assertions for both returned finders. Its strict check reported 11 raw-pointer errors, 42 unanswered obligations, 15 unavailable proofs, 13 test-macro errors and the same two foreign calls.

### Hashing and cache checks

The complete `twox-hash@2.1.4` library passed MIR with Cargo's `alloc`, `std`, `xxhash3_128`, `xxhash3_64` and `xxhash64` features. The [shared slice pass](../scripts/rattle/translator/src/borrowed.rs) made the private unsized `Secret([u8])` into a transparent value containing one shared slice. The old `&Secret` and the new value both occupy 16 bytes aligned to 8 on this target. The one constructor now wraps the slice directly. It copies no bytes and keeps the caller's lifetime. Rustc checked 1,034 call and field observations in the library and 1,649 in the test configuration. The checks also covered repeated type fragments in macro expansions. They leave the original preconditions on length and initialization to the caller.

The [release audit](../scripts/rattle/translator/audit/twox_release.py) compared 2,053 cases twice, with the normal detector and both forced answers. These cover the 64-bit and 128-bit one-shot and streaming APIs, legacy checksums, alignments, cutoff lengths, supplied parameters and rejection cases. Each instrumented process consulted the native detector once. QEMU observed packed products in the selected 128-bit and 256-bit bodies. In both Rattle kernels a 64-byte stripe still uses full-width packed addition, XOR, shuffle, shift and unsigned multiplication. The 128-bit test forces one detector result on an AVX2-capable emulated CPU. The rest of the Rattle executable still requires AVX2.

The ordinary build verified the SIMD support library. The hash library and its test version each reported 13 unanswered obligations and three raw-pointer diagnostics. The CPU detector reported two foreign-call diagnostics in `run-OHAR8b`. The runtime binaries have no proof verdict.

The [cache comparison](../scripts/rattle/translator/audit/cache_release.py) built `bald-input-cache-check` without changing any of its Rust files. Selecting the same five dependency features produced the same generated hash package. The two-package closure passed MIR, with the same strict-build failures in its dependencies. The four non-Kani integration test bodies ran verbatim through a standalone driver. Another 782 output rows matched Cargo twice, including the two forced detector settings. An independent byte model checked 756 file rewrites with holes, truncation, reordering, overlaps and empty writes. The driver also covered 1,026-word key material and rejected 40,800 corruptions of five revision fields. These checks do not establish Kani's universal property.

#### Hash timings

The [timing driver](../scripts/rattle/translator/audit/twox_bench.py) ran four optimized executables in rotating order on one pinned CPU. Each of three builds used one warm-up and 16 measured repetitions per case. The table gives the range across those builds of the median paired Rattle-to-Cargo CPU ratio. The input starts seven bytes into a reusable buffer. The streaming case feeds three slices with a 16-byte middle write.

| Bytes | One-shot | Streaming |
| ---: | ---: | ---: |
| 16 | 1.43–1.44× | |
| 240 | 1.52–1.56× | |
| 241 | 1.89–2.06× | 1.40–1.49× |
| 4,096 | 0.98–1.03× | 2.28–2.33× |
| 65,536 | 1.28–1.36× | 3.22–3.49× |
| 1,048,576 | 1.27–1.37× | |

The two matched rustc controls had identical executable bytes on all three builds. The second control retained the 71 slice-wrapper edits and used the original CPU and intrinsic interfaces. Both also passed the 2,053-case comparison. These timings describe hot, repeated buffers and include process startup. They cannot predict whole-link latency.

The [instruction check](../scripts/rattle/translator/audit/twox_trace.py) traces the same executables separately. For a 65,536-byte hash it subtracts the first call and checks two successive increments in the named loop and library bodies. Both builds executed 2,300 packed 256-bit unsigned multiplies on each path. For streaming, Rust executed 28 vector stores and Rattle 2,215. Two stores to the accumulator in Rattle's inner loop each ran 1,023 times. Rust kept the corresponding values in registers across stripes. Direct hashing used 36 and 258 vector stores respectively. These guest counts exclude other helpers and cannot assign a cycle cost to any one instruction. In separate experiments a local copy of the accumulator, stronger inlining of the AVX2 functions and their combination all left the 64 KiB streaming case at least 2.9× slower. The translator retains the original loop.

### The system allocator boundary

The [compiler adapter](../scripts/rattle/translator/compiler/system.rs) resolves standard allocator bindings, identifies which methods a custom implementation actually provides and rejects global installation or missing defaults. The [native build](../scripts/rattle/translator/src/system/native.rs) uses the reference rustc and the actual `std::alloc::System` implementation. The ABI passes pointers and machine-word sizes and alignments. An ordinary object still referenced a Rust-private allocation fallback. Whole-crate LTO and checked section extraction left four exported functions with ten relocations to seven libc symbols. Two fresh builds produced identical archives. A separate check caught a toolchain difference when the translator ran directly from a shell. The [archive builder](../scripts/rattle/translator/src/host_archive.rs) now resolves rustc in the original working directory before entering the temporary build directory. The repeated experiment used Bald's pinned Rust 1.100.0 throughout. The checked helper retains normal proof checks. Rattle rejected all four unsafe foreign calls without contracts.

The [runtime audit](../scripts/rattle/translator/audit/system_alloc.py) ran the same [client](../scripts/rattle/translator/fixtures/system.rs) under direct Rust, Rust through the foreign archive, and Rattle through the same archive. Each checked 272 layouts at alignments from one byte to 64 KiB, zeroing, growth, shrinkage, preservation and release. For 51 additional deliberate failures the client forced the returned pointers to remain observable. Separate instrumented builds recorded identical libc arguments, including the switch to `posix_memalign` above 16-byte alignment. Each ordinary binary issued 102 failed mappings. All 51 initial sizes matched. Eight Rattle retries requested an additional 4 KiB. Retaining a small unrelated allocation in the Rust control also shifted retry sizes by one page. No retry delta is omitted from the report.

These unproved foreign calls leave Bald's choice of global allocator unchanged. The standalone `allocator-api2` 0.2.21 probe still stops on general unsized boxes. The [closed-application check](#allocator-backed-slice-ownership) covers the slice owners in the captured program and uses the same System helper.

## Cargo inputs and unsafe conversions

The [host-tool pass](../scripts/rattle/translator/src/procedures.rs) selects a Cargo-built derive implementation for the requested features and profile. A [compiler observer](../scripts/rattle/translator/compiler/derive.rs) invokes Rust's real derive expander and records the result at the invocation. A second compilation consumes the resulting source without the host macro library. It must have the same expansion and MIR in both library and test mode. A [narrow exception](../scripts/rattle/translator/src/procedures/materialize/assertion.rs) accounts for the panic machinery used by different Rust editions on the failure path of an anonymous unit constant. The condition, literal diagnostic and all other MIR must still match. Both compilations evaluate the assertion. Tests reject changes to guards, messages, branches, other functions and runtime panic sites.

In the COFF header dependency graph, four derives implement the two marker traits on two real headers. The two layout assertions survive. The [control client](../scripts/rattle/translator/fixtures/reach/records.rs) checked a 20-byte header, a 40-byte section record, a deliberately unaligned input and malformed relocation tables. Its extended case contains a count record and 65,535 real entries.

The release application capture validated the projection of all five libraries. The ordinary standalone dependency still exposes unsupported unsized ownership APIs. Only the closed application permits the omissions, including unused conversions involving boxed, reference-counted and atomically reference-counted slices. [The COFF comparison](../scripts/rattle/translator/audit/records.py) matched the Rust output twice for all cases, including reads and writes of 65,536 inputs in each byte order. Both versions of the reader compile to a single unaligned 32-bit load, an optional byte swap for big endian and a return. The strict build failed, including unsupported proof references to the concrete byte-order implementation. Execution used the separate unproved path.

The [test resolver](../scripts/rattle/translator/src/test_scope/dev.rs) checks supplemental Cargo test dependencies in a separate build directory. A workspace helper that shares types with the library under test must use the same Rust metadata for those types. The focused generation for `bald-parallel-write` and `bald-section-class` covered 13 packages including the shared and transitive test inputs. This measures generation only.

The supplemental feature check in `run-FbF23y` compiled `bald-aarch64-got-relax` with two Cargo test graphs. Of 20 units, only the features of `bytemuck` changed. The workspace added `avx512_simd` and `extern_crate_alloc`, reproducing the application's selection. The test metadata remained separate from the release build. The [packed field pass](../scripts/rattle/translator/src/packed/edit.rs) rewrote 27 field accesses, including two indexed compound assignments in test code. The six-library standalone `run-43i0ub` generated every library and stopped at the unsized raw pointers in the full `bytemuck` API. A [separate strict example](../scripts/rattle/translator/src/packed/tests.rs) passed for both array and slice updates. A side-effecting right-hand side changed the index and old value before a side-effecting index ran once.

The [clean generation check](../scripts/rattle/translator/audit/repeat.py) runs one binary twice with empty Cargo targets and separate staging workspaces. It checks the toolchain, graph, source inputs, generated bytes, diagnostic text and probe status. Trial paths may vary. It verifies each raw Cargo log by digest before removing the temporary path from its contents for comparison. The RELR control succeeded twice. The standalone COFF control reproduced its interface blocker twice. The full release probe of Bald also reproduced all generated bytes, reports and blockers on two clean runs. That snapshot preceded the initialized-slice and buffer conversions. Of 1,556 Cargo packages, 211 reached generation and 142 passed MIR. The generated dispatch support library was counted separately. The run still failed overall. A closed-application probe that removes unused source has different coverage.

The [ownership rewrite](../scripts/rattle/translator/src/box_slice.rs) consumes an existing Global allocation with a vector of exactly the required capacity and transfers it to a boxed slice. It accepts a mutable slice or a raw slice pointer made with the standard constructor, either inside the call or in a single-use local. The reverse direction supports an immediate inherent pointer cast or an explicit cast with a sized mutable destination. The generated helper consumes the box as a vector and transfers ownership of its buffer without reborrowing any elements. The original thin cast stays in place.

For a typed cast between raw slice pointers the translator keeps the data pointer and element count together. The original cast preserves the count even when the element type changes. A separate pattern preserves an explicit length calculation and the mutable borrow used to construct a new slice. Both require adjacent single-use locals. Rustc checks the resolved types and bindings under both library and test configurations. The full release `bytemuck` source now generates with 14 boxed-slice sites. Its Rattle interface still fails on four unsized types and 28 non-C function signatures.

The [runtime check](../scripts/rattle/translator/audit/box_slice.py) observed unchanged pointers, zero-filled storage, zero-sized elements, uninitialized elements, empty buffers, layout overflow and exactly 4,134 element drops. Flattening pairs of `u16` doubled the count and retyping the result to `i16` retained that count and the same allocation. The optimized public handoff of a boxed slice of 128-bit integers consists of `mov rax,rdi` and `ret` in both Rust and Rattle. The five functions `__ob`, `__om`, `__rt_wide-__rp`, `zeros` and `borrow` have unanswered proof goals. Ownership, alignment, initialization and the allocation layout are obligations of the caller. The Rattle capacity model also bounds zero-sized vectors by the maximum signed pointer-sized integer.

This rule covers the allocation and deallocation expressions in the locked Crossbeam Deque. The separate scheduler experiment still uses its reviewed zeroed buffers. A thief can read a slot speculatively, so preserving an uninitialized allocation cannot address the concurrent access problem.

### Comparing independent native builds

Two clean release builds of the selected allocator differed at two byte offsets in the archive. Both belonged to the time string emitted by `mi_options_print`. Two more builds with `SOURCE_DATE_EPOCH=0` had identical file hashes throughout the output directories. The archive SHA-256 in that comparison was `00baad558f383bd2c31fd4ff13778954c235ed26d514760be12319e4de7e7846`. The [manifest check](../scripts/rattle/translator/src/reach/manifest.rs) supplies a common build timestamp to private Cargo builds. It keeps the full output digests and rejects any remaining difference. A test build script writes the timestamp it actually receives and the Rust comparison checks the two independent outputs.

### Generated files and module names

The [generated file pass](../scripts/rattle/translator/src/script/generated.rs) checks the actual `OUT_DIR` read at each include. A trial build uses a distinct file for each call, even if several calls refer to the same source. Rustc has to confirm the paths. The translator compares expanded tokens and MIR before and after embedding the contents. The comparison uses stable method identities so moving generated text ahead of a derive can change the method's line number without changing the method. It preserves whitespace inside literals and still rejects changed values from `line!()`.

A private macro in another file can define modules whose names Rattle needs at the crate root. The [module pass](../scripts/rattle/translator/src/script/preload.rs) transports the identifiers through the call and keeps the predicates on the declarations. Rustc checks the original macro, its invocation and the files selected in both builds. The strict small test keeps a test-only module. A separate release probe for `bald-driver-options` (`run-IGM19s`) generated all twelve packages. Its real generated-input packages kept the same labels as before these checks. Two packages passed MIR. Other packages still depend on the blocked thread API.

In `run-PG2bUS`, `serde_core` 1.0.229 with `std` and `result` advanced from an unsupported `OUT_DIR` in a macro to the Rattle interface check. Cargo generated `private.rs`. The root macro passed five names. Rustc selected `de/mod.rs`, `ser/mod.rs`, `format.rs` and `private/mod.rs` in both builds, leaving `std_error` inactive. Six interface errors remain in the implementations for `dyn Expected`, `CStr`, `Path`, `OsStr`, `Box<CStr>` and `Box<OsStr>`. The `serde_json` release probe (`run-5G1Ucf`) reproduced that boundary. Its `itoa` and `memchr` dependencies passed MIR. Its floating-point formatter also needs unsupported x86-64 operations.

### Borrowed paths and error messages

The [application test](../scripts/rattle/translator/src/reach/markers/view_tests.rs) selects `serde_core` 1.0.229 with the linker's `std` feature set. Cargo supplies `private.rs`. The compiler identifies unused view implementations, checks the remaining trait calls and rechecks a `Display` delegate on a shared reference. The [path conversion](../scripts/rattle/translator/src/standard/path.rs) uses the standard borrowed constructor. On 30 December the two-unit comparison retained 2,527 bodies and 9,105 references. It removed 35 records and matched 1,149 renumbered bodies and 72 renumbered targets. The translated dependency passed Rattle's MIR check.

The [same program](../scripts/rattle/translator/fixtures/reach/borrowed_paths.rs) ran in Rust and unproved Rattle. Both languages borrowed the original storage for all six strings and their byte slices, including an embedded zero and a Unicode path. They emitted identical messages for invalid UTF-8, a wrong type and a wrong length. These results cover this application. Other clients can require the removed public implementations or a bound on the unsized object.

### Shared equality predicates

On 30 December, seven of the nine packages selected for `bald-macho-tbd-syntax` passed Rattle's MIR check. That includes `serde_core` with the linker's features. The [equality check](../scripts/rattle/translator/compiler/equality.rs) subsequently resolved both comparison directions in `serde_json` 1.0.154 to its original local function. Rechecking that projected dependency with these changes generated the library. Its Rattle interface still rejected `Reference` instantiated with `str` and `[u8]`. This is the distinction between an input borrow and a borrow of the reader's scratch buffer.

The [separate operator fixture](../scripts/rattle/translator/fixtures/reach/equality_delegates.rs) ran in original Rust and unproved Rattle. Both checked twelve comparisons for each of 25 pairs of inputs, including empty strings, Unicode and embedded zeroes. The [refusal tests](../scripts/rattle/translator/src/equality/delegates.rs) changed the predicate, changed only the test configuration, supplied a transformed argument or made a helper observe its caller.

### Enum ownership and lookup clients

The [boxed payload client](../scripts/rattle/translator/fixtures/reach/owned_variant.rs) ran 16 successful moves and 32 fallback paths in Rust and in unproved Rattle. It checked that each moved string kept its buffer address and that both the untouched field and the result were dropped once, at separate points. The [constant borrow client](../scripts/rattle/translator/src/promoted/tests.rs) checked a default reference and a second free function returning a promoted variant.

The [lookup client](../scripts/rattle/translator/src/slice_calls/keys.rs) exercised one shared specialization used in two modules, a separate mutable method and a retained generic method with a sized string argument. Both backends returned the same values and preserved the address through an update. The cases include a missing key, a Unicode key and an embedded zero. Substituting a constant key for the lookup or mutation failed the Rust MIR comparison.

### Two independent result lifetimes

The first successful runtime experiment with associated types in the enum changed Rust lifetime variance. A client could no longer shorten either borrow. The [revised transformation](../scripts/rattle/translator/src/enum_views.rs) puts the references themselves in the enum and uses an associated type only for the producer signature. Rust accepts lifetime shortening on both the original and the generated representation. The native comparison exercised two possible buffers and four inputs, checking the bytes and addresses of all successful borrows.

On the projected `serde_json` source, the [observer](../scripts/rattle/translator/compiler/enum_views.rs) identified two text calls and one byte-slice call to the same private method. Both Rust enum layouts use 24 bytes with 8-byte alignment. The constant borrow elsewhere in the crate renumbered 106 allocations in each compiler mode. The [label check](../scripts/rattle/translator/src/mir_labels.rs) matched their references and contents. The automatic result passed Rattle's interface check. Two unsized string arguments to map serialization still failed the library MIR check at this point.

### Forwarding through shared references

Changing a blanket implementation from `?Sized` to `Sized` produced a working native example, then broke five generic calls when rustc compiled the original JSON consumer. The [reference pass](../scripts/rattle/translator/src/ref_delegates.rs) retains that blanket. It checks each explicit implementation in a temporary Rust control, where the additional size constraint makes Rust coherence checks possible. The generated package records its supported trait methods and pointees in `ref_delegates.json`.

The locked versions use the pattern for serialization of borrowed strings and slices, for three methods of the JSON indexing trait, and for its private marker trait. A separate [native client](../scripts/rattle/translator/src/ref_delegates/tests.rs) compared Rust and Rattle on UTF-8, NUL, empty text and slices, a sized input and mutation through a returned reference. A conflicting inherent method blocked generation.

### Unsized arguments in generic calls

The two struct serializers in the locked JSON consumer pass a string key to the map trait's default entry method. The default delegates to the concrete map's key method, which calls the key's serialization method. Changing the type parameter from `str` to `&str` is valid here because the intermediate methods only forward that argument. The reference serialization method was independently checked against its Rust specialization.

The [compiler pass](../scripts/rattle/translator/compiler/ref_flow.rs) follows these calls across the crate boundary and checks actual selected implementations. A [two-crate control](../scripts/rattle/translator/src/ref_flow/tests.rs) exercised the full path with ordinary, empty and non-ASCII keys, including a NUL. Tests that inspect a type name, ask for the size of the reference, take an address or repeat a call were rejected.

### Mach-O text stubs and JSON

The [locked comparison](../scripts/rattle/translator/src/reach/client/json_tests.rs) uses `bald-macho-tbd-json-schema` as the library root, with `bald-macho-tbd-syntax` among its dependencies. It uses the repository lockfile, target, release profile and build scripts. Cargo disables incremental compilation for the reachability captures. The graph query and replay now use that same setting even when the test suite uses incremental builds.

The [JSON client](../scripts/rattle/translator/fixtures/reach/json_operations.rs) exercises struct serialization, string and byte borrowing, escaped Unicode, nested indexing and mutation, default null values, and the conversion of syntax, EOF and I/O errors. It compares pointers into the input and checks invalid UTF-8 as both text and bytes. The original Rust libraries are compiled independently.

The parser removes an empty target list in two places. A generic key parameter would become `str` in both calls. The [provider](../scripts/rattle/translator/src/slice_calls/exports.rs) adds a hidden concrete method on the map. The [caller](../scripts/rattle/translator/src/slice_calls/imports.rs) uses the recorded method identity to redirect each call. The active implementation still removes a borrowed key directly from the tree. An alternative build using insertion order may select a different body and needs its own checks.

The [parser client](../scripts/rattle/translator/fixtures/reach/text_stubs.rs) checks both removals, retained architecture filters, symbols, re-exported libraries, an anchor, multiple documents, a policy callback and four malformed inputs. The expected output includes the complete JSON and the exact error text. The comparison covers this closed graph and these clients. It provides no whole-linker proof.

All ten selected packages passed the Rattle interface and MIR checks. The [schema client](../scripts/rattle/translator/fixtures/reach/tbd_schema.rs) also checked the exact errors on seven malformed inputs. Its nine map lookups include two inside macros. The [compiler check](../scripts/rattle/translator/compiler/binding_expansion.rs) compares the expanded syntax on both sides, accounting only for the resolved method substitutions. Duplicating the argument or turning it into a string fails the check. The program outputs matched for the independent Rust reference and the unproved Rattle executable.

All nine packages passed stock Rattle MIR on x86-64 Linux, including three workspace libraries and six external dependencies. The Rust comparison preserved 4,817 bodies, 18,158 references and 227 monomorphization records after removing 49 records. Rebuilding the generated libraries reproduced every package label. The unproved native executable matched the original Rust output byte for byte on the JSON checks, three successful parser calls and four rejections.

### Error ownership and context

The two-library release probe for `bald-error-core` (`run-WLadq8`) passed MIR. Both roots were `.rs` files. The translator preserved the linker library and its tests byte for byte. For `anyhow` 1.0.104, six construction sites use one private table with seven slots and twelve calls. The [callback key](../scripts/rattle/translator/src/callbacks/table.rt) holds the method table in one word. The [raw view](../scripts/rattle/translator/src/raw_views/view.rt) keeps the data pointer and table together. Both are native Rattle. The caller in `ptr.rt` uses the Rust dialect.

The [audit](../scripts/rattle/translator/audit/error_views.py) checks both libraries' identities and inputs. It changes the dialect of each helper separately on private copies. The Rust dialect rejects the explicit `T: Drop` bound on the conversion. Removing just that bound makes the compiler require `Drop` for a separate parameter representing a dynamic trait. The actual callers fail for both helpers. This is a constraint on the current implementation. It does not rule out a different encoding.

The [optimized client](../scripts/rattle/translator/fixtures/error_views.rs) agreed with its expected output twice under each compiler. It checked the following behavior.

* `Error`, `LinkError` and their `Option` forms had eight-byte size and alignment on x86-64.
* 384 cases combined 32 over-aligned payloads, two constructors and six exits. A failed downcast retained the chain. The exits dropped it, extracted one of three owned values, or boxed it with or without reallocating. Each payload and both contexts were dropped exactly once.
* 256 category chains covered every pair of the linker's eight categories in four contexts. The innermost category, cause and printed messages survived.
* Four threads made 512 shared reads. A separate transfer returned an owned error from a worker. The tests also checked boxed foreign errors, an I/O error and lazy success.

The four original Bald tests passed under Cargo and the unproved Rattle test harness. Bazel produced library and test theorems for `bald_error_core`. The dependency still reported 23 proof diagnostics in each configuration. The client had one more for `Any` and `TypeId`. The executable therefore ran separately without a verdict. The experiment measures neither throughput nor all thread interleavings. The translated dependency's concrete dereferences and trait-object views still need a general solution for callers that rely on generic `Deref` or `AsRef` bounds.

### Associated types in method calls

The [projected method check](../scripts/rattle/translator/src/bounds/calls.rs) uses the local implementation's written trait bound and the type arguments chosen by rustc. It qualifies a by-value call if the method's inputs leave an associated type argument undetermined. A [two-way dispatch client](../scripts/rattle/translator/src/bounds/calls/tests.rs) has two possible implementations and uses both. The original dialect source stopped at method inference. The transformed executable and original Rust executable both printed `23 37`.

The same rule selected `private_min` and `private_max` in the release source of `typenum` 1.20.1. Original and edited Rust MIR matched in library and test configurations, including both target methods and the associated type. Arithmetic in generic associated constants remains a separate compiler error. Resolving calls alone does not count the package as translated.

### Associated type defaults

The [projection pass](../scripts/rattle/translator/src/projection.rs) handles a default like `O = <R as Reader>::Offset` on a type that also requires `R: Reader<Offset = O>`. Rattle can treat the default as depending on itself. The emitted Rust keeps the equality and obtains the default through a separate trait. The trait is public inside a private module so downstream code can omit `O`. A fully private trait failed when used in an external crate. A [separate consumer](../scripts/rattle/translator/src/projection/tests.rs) passed strict comparison on two implementations with different widths, explicit and omitted arguments, struct, enum and trait defaults. Rust refused a caller with the wrong explicit width.

On 29 December `./run probe gimli@0.34.0 --release` (`run-Lr4bLK`) handled 20 defaults across the complete reader. Rustc resolved each original associated type through the generated implementation in both builds. The typed MIR hashes matched for 4,532 library records and 6,020 test records, including constants and promotions. Source locations were checked separately. Sixteen unchanged files were absent from both compiler input inventories, including the disabled writer. Input tracking includes successful module lookups and binary includes.

Two clean `gimli@0.34.0` release probes (`run-Qog9Xf` and `run-Z8fjL0`) reproduced the same report and interface failure. The first full Bald comparison had exposed a path-dependent digest. Rust records the temporary source directory in `TestDesc::source_file` on 299 of 6,020 test records. The translator now checks every typed MIR record before and after the edit with its original paths and repeats the check with the package source directory mapped to `/bald-source`. The second comparison supplies the published digest. Both must agree on record identities. The manifest counts the records changed by remapping, zero of 4,532 for the library and 299 for tests. Changing a test body or dropping a record fails the check.

Those earlier probes stopped at the recursive stack constraint on `UnwindContextStorage`. Separating the rule storage changed what external implementers had to provide. It also exposed competing trait implementations, a raw slice and a call to `Box::leak`.

### Recursive record storage and DWARF

Release probe `run-pHd2zz` of `gimli` 0.34.0 passed the stock Rattle interface and MIR checks with `read`, `read-core` and `std`. The [equality check](../scripts/rattle/translator/src/projection/equality.rs) selected a shared equality trait for 18 of 20 defaults. Both typed Rust MIR comparisons matched for 4,532 library and 6,020 test records. These figures describe the defaults pass alone.

The [record pass](../scripts/rattle/translator/src/projection/cycle.rs) carries the rule storage projection as an additional type argument. It leaves the fields alone. An alias preserves the parameter list and a blanket implementation supplies the associated type constraint. Implementers choosing their own row storage need the concrete record spelling in the type definition. The translator also checks downstream implementations and [comparison drivers](../scripts/rattle/translator/fixtures/gimli.rs). Layout, type names, trait bounds and inference still need checking for each new use. The smaller two-crate case passed Rattle's strict build and the client comparison.

The [destruction pass](../scripts/rattle/translator/src/drop_slices.rs) retains the mutable reborrow and a guard for the unprocessed tail. The [ownership pass](../scripts/rattle/translator/src/box_slice.rs) accepts the leak of a boxed slice using the global allocator. Each pass compares source positions and compiler input sets before and after its edits. In this reader build, 16 unchanged source files were unread in both library and test mode. A file used only in tests or read through a binary include still participates in the check.

Using Rust with the release features and locked test dependencies, all 299 upstream tests passed on the original source and again on the generated source. The test lists matched exactly. This is a Rust regression test for the rewrites. The Rattle compiler result is specific to the selected reader configuration.

The strict comparison in `run-IPFzIn` stopped at theorem checking. The tests reference `test_assembler` from the reader's locked Rust development graph. It has no translation in this selection. The separate contract job was stopped after 50 unresolved imports. The strict comparison remains a failure.

A separate `rattle build --unproved` ran the exact generated reader and translated [DWARF driver](../scripts/rattle/translator/fixtures/gimli.rs) from that attempt. The driver checked register rules across four rows, reused heap and fixed storage, recovered after overflowing and underflowing the fixed stack, and checked 375 expression pieces and three malformed expressions. The original Rust executable and Rattle agreed on the exit status, standard output and standard error. The output digest was `3aa2c83649a55781b207492690469a077d88bc5112f986c27af0309160c79276` on both. This run did not exercise the 299 unit tests under Rattle.

### Collection dispatch

The [locked collection check](../scripts/rattle/translator/src/forward/tests/locked.rs) uses `hashbrown` 0.15.5, `allocator-api2` 0.2.21, `equivalent` 1.0.2 and `foldhash` 0.1.5. Its root test graph alone activates only allocation support in the allocator dependency. The control explicitly selected the same features as Bald, including the standard library. Cargo's unit graphs matched after checking the selected sources and accounting for their paths. All 103 tests passed twice on each tree under rustc. This includes cloning after a panic, drop counts, leaks and extension from borrowed collections. The staged tree applied method forwarding and the private wide-parameter rewrite. The complete dependency still has target-specific blockers.

The ordinary release probe generated all four dependencies with the allocator and SIMD changes. Only `foldhash` and `equivalent` passed MIR. The [function address rewrite](../scripts/rattle/translator/src/fn_address.rs) uses Rattle's `core::ptr::fn_addr` with a typed function pointer. The [locked seed comparison](../scripts/rattle/translator/audit/foldhash.py) produced the same 209,968 bytes for 4,608 observations twice. The deterministic values agree across processes. The randomized part checks a state's copy against its source inside the same process. Seven proof diagnostics involving pointers and initialization remain.

The [generic indexing tests](../scripts/rattle/translator/src/slice_output/tests/generic.rs) check receiver and index evaluation with observable side effects. A direct bracket on the native receiver produced `132142142132` instead of Rust's `123124124123`. Calling the accessor first keeps the latter order. For the locked allocator, the translator verified 22 indexing calls in both Rust modes, accounting for 44 changes to the last use of anonymous operands per mode and ten local macro expansions. The borrowed `SliceIndex` accessor is a separate target rewrite. It requires its own Rattle checks.

The type checker initially caught five uses of `clone_from` through a hasher with the default implementation. It also found a test that counted through a specialized fold and two extension chains where standard adapters reached that fold. The translator now follows the selected implementation and its parameter substitutions, including nested wrappers whose parameter order differs. It emits the default companion only for a demanded concrete type whose owner resolves the default in both builds.

Two smaller Rattle checks separate return values from the work that produced them. Three counts called the optimized fold three times and shared one compiled instance. Inlining a new closure at each site previously made three instances, which the comparison rejected. In the extension test a counter recorded 1,000 for converting the input, 10 for checking the size hint, one for the optimized fold and 100 for each call to `next`. Both languages recorded 1,011 and returned 42 and 6. The focused examples passed Rattle's ordinary checks. These counts establish which methods ran, without establishing a throughput result for a complete collection.

### Joining byte buffers

The compiler [identifies](../scripts/rattle/translator/compiler/join.rs) the standard slice operation and stable byte views. The [extension trait](../scripts/rattle/translator/src/join/library.rs) computes the exact capacity and bulk-copies each part, preserving argument evaluation at the call site. Its strict end-to-end check covers borrowed slices, owned vectors and mixed `Cow` values, including 1,024 parts and empty pieces.

The [quoting audit](../scripts/rattle/translator/audit/byte_joins.py) uses all of `shlex` 2.0.1, with one edited method name and a new import. The original Cargo and generated Rattle programs each ran twice and matched on 65,540 cases. All 512 NUL-containing inputs produced the expected error by default. Permitting NUL let every case round-trip, including all 65,536 two-byte words. Four UTF-8 obligations in the library's three string conversion functions are unanswered. The same checks fail in its test configuration. The separate runtime build has no verdict.

### Allocator overrides at startup

The [release comparison](../scripts/rattle/translator/src/script/archive/tests/allocator.rs) selected `mold-mimalloc-sys` 0.1.49 with `cty`, `extended`, `override` and `v2` from the linker graph. It kept the exact archive produced by Cargo. Both the binding library and `cty` passed Rattle's interface and MIR checks. The [reader](../scripts/rattle/translator/src/script/archive.rs) compared 96 C declarations against debug information in the defining object. Its inventory distinguishes 297 additional strong functions from two weak definitions and a hidden thread-local variable.

The [type check](../scripts/rattle/translator/src/script/archive/dwarf.rs) follows `mi_heap_t` through its typedef to `struct mi_heap_s`. Six unsafe calls accept `mi_option_t`. The binding uses a signed 32-bit alias for an unsigned C enum. All 45 C names, including aliases, fit both representations. The observer checked the 15 constants expressed through that Rust alias. It records the remaining caller obligation. The test separately checked the two numeric options used by the linker, 4 for arena eager commit and 23 for arena reserve. A declaration match cannot establish valid calls in arbitrary clients.

A Rust `#[used]` pointer to `mi_malloc` keeps the defining object linked. On Linux the pinned rustc also emits a retained slot. The generated package checks a separate assembly file with the same pointer, alignment and retention flag. The test locates the slot in the linked image and checks its target. The original `mi_process_attach` and `mi_process_detach` hooks remain in the archive. An [independent test](../scripts/rattle/translator/src/script/archive/tests/lifecycle.rs) verifies startup, the body of `main` and shutdown in order when no client calls into the archive.

The [same client](../scripts/rattle/translator/fixtures/reach/allocator.rs) ran in Rust and unproved native Rattle. It allocated with `malloc`, checked ownership and usable size, freed with `mi_free` and exercised the opposite direction. It changed and restored an option, allocated through a separate heap, checked ownership and deleted that heap. This checks interposition in the client. Bald's Rust startup function also changes huge-page policy and remains a separate integration task. No proof was added for the foreign allocator.

```sh
cargo test --locked script::archive:: -- --include-ignored --test-threads=1
```

### Native compression archives

The two release probes `run-mIRRv9` and `run-CsnPGO` generated the unmodified `libdeflater` 1.27.1 wrapper, `libdeflate-sys` 1.27.1 and `zstd-sys` 2.1.0+zstd.1.5.7 through MIR. The C implementations remain in their Cargo-built static archives. All three roots use the Rust dialect. The only active Zstd feature was `std`. The translator embedded one checked-in bindings file, left out five inactive includes and made the C blocks explicitly unsafe. The [reader](../scripts/rattle/translator/src/script/archive.rs) checked 21 and 68 Rust signatures against the C compiler's debug information. Four and 272 more functions lack Rust bindings here. Three and two data objects, four hidden Zstd code labels and four optional Zstd trace symbols also stay visible in the inventories. A separate [fixture](../scripts/rattle/translator/src/script/archive/tests/c_types.rs) rejected changes to function, callback, pointer, struct and enum types.

The [client](../scripts/rattle/translator/audit/native_compression.rs) passes a failing allocation callback, tests the options record size and checks Zstd parameter bounds returned by value. The [comparison](../scripts/rattle/translator/audit/native_compression.py) ran the same source with the original Rust libraries, generated sources under rustc and generated libraries in stock Rattle with fallback disabled. All three used the same two archive files. The six transcripts agreed exactly at 17,036,496 bytes. Each covered 1,152 streams across raw DEFLATE, zlib, gzip and Zstd, four levels, three data patterns and 24 lengths up to 256 KiB. The system decoders recovered all original inputs. The client checked both ends of the buffers, 1,104 short destinations and 1,152 truncated inputs. Each of the three libdeflate formats reported bad data 253 times and insufficient space 35 times on truncation.

The later `zstd-safe` 8.0.0 probes `run-BazI6h` and `run-CxxgZn` passed MIR for both the wrapper and `zstd-sys` with only Bald's `std` feature. They generated the same source label. The translator preserved the original `lib.rs` as test input data, expanded thirteen constant aliases, left out two inactive includes, made the slice default explicit and forwarded two vector pointer methods without forming a slice over spare capacity. It added three private copies for calls on mutable byte slices, including dictionary compression and decompression. These copies remain in the Rust dialect. The [compiler check](../scripts/rattle/translator/compiler/slice_calls.rs) compares the instantiated bodies, closures, caller MIR and number of calls per caller. Seven further cross-file calls in the test build were left untouched. A [small example](../scripts/rattle/translator/src/slice_calls/tests.rs) passed the strict Rattle proof build. Changing dispatch, a captured value, a caller argument or a repeated call failed the corresponding Rust checks.

The [upstream test comparison](../scripts/rattle/translator/audit/zstd_tests.py) retained the selected failure. The original and generated Rust tests call `train_from_buffer` in `test_dictionary` while `zdict_builder` is off. Both reported E0425 at the same line with the same gated definition. With the extra feature in a separate locked test build, all seven tests passed twice on each tree. This used the upstream test dependency. Neither the library build nor its C archive gained that feature.

The [Bald client](../scripts/rattle/translator/audit/bald_compression.py) extracted `native_zlib`, `native_zstd` and `streaming_zstd` from [the linker](../crates/bald-input-decompress/src/lib.rs) with their original bodies and threshold. The six runs of the three release configurations reproduced the same 5,161,328 bytes. Separate system decoders recovered all 162 streams for 54 inputs up to 819,201 bytes. The original policies accepted 33 native zlib cases, 19 single Zstd frames including eight high-ratio cases, and 28 multi-frame cases. The checks cover allocation pointers, short buffers, dictionaries, truncation and incorrect output sizes. The comparisons kept the original C implementations. The Rattle clients ran with fallback disabled and without a proof verdict. The C code still needs contracts. This covers the extracted functions and leaves full linker integration open.

### Compression buffers and block decoding

The [slice conversion pass](../scripts/rattle/translator/src/buffers.rs) recognizes a standard boxed-slice conversion to a boxed array with the same element type, Global allocator and original error box. It also recognizes a mutable slice binding passed to both inherent `Cell` methods that form a shared cell view. Both compilers consume the same [support source](../scripts/rattle/translator/src/buffers/library.rs). This keeps `#![forbid(unsafe_code)]` in the caller. Rattle's own `slice::as_cells` is private. The support code relies on the cell layout used by core. Two support functions have unanswered proof goals. The runtime comparison is unproved.

For the 28 December release probe of miniz_oxide 0.9.1, the staged dependency differed from the original in two files. Three array conversions in the compressor and a cell view in the decoder changed. Only one new trait import and one removal of an unused import were necessary. The adler2 2.0.1 source stayed identical. Both original libraries and the generated dependency passed MIR with the selected features, including block boundaries.

The [ownership client](../scripts/rattle/translator/fixtures/buffers/main.rs) observed pointer reuse on both length outcomes, empty and zero-sized inputs, exactly three drops on the ownership transfer and interleaved reads and writes through overlapping views. The [instruction check](../scripts/rattle/translator/audit/box_slice.py) examined the entire conversion of a 32,768-element slice of 16-bit words. Rattle used six instructions, including the length test. Rust used eight and returned the result through an output parameter. Neither sequence copies the contents or allocates. The cell view reduced to two register moves and a return on both compilers.

The [compression comparison](../scripts/rattle/translator/audit/compression.py) ran the Cargo build, staged sources under rustc and staged sources under Rattle twice each. The [1,065 cases](../scripts/rattle/translator/audit/deflate_cases.py) included 505 expected failures. All six executions returned the same 32,016,522 bytes, including compressed streams, error statuses and partial output. Python zlib decoded the generated raw and wrapped streams. Four hand-encoded fixed blocks force a copy of length three at distances one through four. The block-boundary checks use the loop from [Bald's decoder](../crates/bald-input-decompress/src/lib.rs) up to its checksum call. A sync-flushed stream that still needed the earlier dictionary was rejected at the split and accepted as a whole. This does not exercise the separate zlib-rs checksum implementation, parallel partitioning or native fast paths. End-to-end throughput and peak memory still need measurement.

### Zstd frames and test inputs

On 29 December, `run-IhmbVP` translated the two-library release closure of `ruzstd@0.8.3` through MIR, including the same hash features as the linker. The selected Cargo graph uses `twox-hash` 2.1.4. The [private bound pass](../scripts/rattle/translator/src/vec_mut.rs) kept all bit writer and encoder method bodies. It substituted a local trait for nine direct `AsMut<Vec<u8>>` bounds and supplied the missing identity conversion and mutable borrow forwarding. No copies, new allocations or intermediate buffers are required for the conversion. Rust rechecked the same 11 conversions and the same call and result type records in both configurations. It compared 2,846 records with 51 concrete vector arguments in the library, and 5,189 with 103 in the tests. The helper itself passed a separate strict library and client comparison with owned and reborrowed `Vec<u16>`.

The Cargo package lacks nine files referenced by its test source. An [isolated Cargo registry](../scripts/rattle/translator/audit/ruzstd_inputs.py) checks all 51 source files against [the recorded upstream revision](https://github.com/KillingSpark/zstd-rs/tree/1c7aafb8e668f9ea2f44e6155bb7429e2442a3c1/ruzstd) and restores the 664 files from the three upstream test directories. The compiler confirmed five active byte inclusions. The [upstream tests](../scripts/rattle/translator/audit/ruzstd_cargo.py) compiled the original and staged Rust sources independently, twice executing every test binary. The upstream test lock selects `twox-hash` 2.1.2. All 62 passed in debug on each tree. In release, 61 passed and `catches_dirty_upper_bits` failed on both. Its expected panic relies on a disabled debug assertion.

The [comparison](../scripts/rattle/translator/audit/ruzstd_release.py) ran each program twice. The Cargo release and the staged Rust control used the same original Rust hash dependency. The Rattle executable used both translated units. All three matched 35,013,789 bytes from 1,103 cases. The inputs include 101 upstream frames. There were 201 frame decodes with checksum observations, 198 calls using Bald's exact output length condition, 453 frame boundary checks using the actual parser, 151 bounded stream reads and 50 encodes in each implemented mode. The independent `zstd` decoder checked every encoded output. All of these checks are separate from the full parallel decoder, the optional native implementation and Bald's error propagation.

Strict checking found 16 library functions with unanswered goals. Six uses of `zstd` in the test configuration failed name lookup. The Rust test metadata establishes no Rattle implementation for this development dependency. The hash library, its tests and the CPU detector still had 16, 16 and one diagnostic respectively. The Rattle runtime measurements are unproved.

#### Zstd CPU measurements

The [serial timing client](../scripts/rattle/translator/audit/ruzstd_bench.rs) decodes the first 16 KiB, the first 256 KiB or the full 1,122,077 bytes of the pinned Rust standard library's `.debug_info`. Exact-size calls use a guarded, unaligned output buffer and walk one or five independent checksummed frames. The streaming case uses one frame and allocates its bounded output anew. Each process checks the plaintext and emits a sum sampled across iterations. The [runner](../scripts/rattle/translator/audit/ruzstd_bench.py) rotates the three programs on one CPU and checks the sum independently. Both series used the same executable hashes with 12 timed samples per workload after warmup. Numbers are medians of paired process CPU times divided by Cargo's.

| Input | Calls per process | Staged Rust | Rattle |
| --- | ---: | ---: | ---: |
| 16 KiB exact | 1,024 | 1.028 / 0.969 | 1.216 / 1.136 |
| 256 KiB exact | 64 | 1.057 / 1.033 | 1.083 / 1.056 |
| Five exact frames | 16 sequences | 1.063 / 0.973 | 1.086 / 1.014 |
| Bounded streaming | 16 | 0.989 / 1.001 | 1.121 / 1.048 |

These ratios include process startup, reading the compressed and reference data and checking the result. The 16 KiB case shows the largest cost. Separating it from the changes in code layout and compiler choices needs more evidence. The benchmark measures neither worker scaling nor linker throughput.

### Paths under a linker root

Linux never produces `Component::Prefix`. Both compilers still have to type-check that match in `bald-chroot`. The release probe `run-wE9xn9` passed MIR with only one local import changed. The [translator](../scripts/rattle/translator/src/path_prefix.rs) asks rustc to identify the standard enum and inherent method in both the library and test configurations. It requires direct matches with a block-local import. It rejects other visible uses, including names in macro input. The Rust check keeps the inherent method and compares qualified MIR byte for byte. Only the newly generated extension import is expected to be unused in Rust. The [Rattle helper](../scripts/rattle/translator/src/path_prefix/lib.rs) recovers the kind and borrowed names from the raw prefix. It preserves the six variants.

The [audit](../scripts/rattle/translator/audit/path_prefix.py) checked two strict executable verdicts. It compared the decoder twice with [Rust 1.100's Windows prefix parser](https://github.com/rust-lang/rust/blob/0ef1bc386059596dada8fb65b50425aab2ea637a/library/std/src/sys/path/windows_prefix.rs) on 105,598 byte strings. These included mixed separators, verbatim and device names, empty shares, non-UTF-8 bytes and 18,401 inputs with no prefix. The decoder client calls the parser directly because safe Linux code cannot construct a Windows prefix component.

A second client ran the actual linker library. It checked command-line scanning, rebasing in place, ownership and the precise bytes of the returned paths. It matched the unmodified Cargo release twice on 121,101 paths with four settings for the root, including parent paths, repeated separators and byte strings that cannot be passed to a filesystem. Of the 484,404 results, 170,733 owned their buffers and 313,671 borrowed their input. These are lexical path operations on Linux. Windows filesystem behavior and a proof of equivalence with Rust remain outside the comparison.

The [script reader comparison](../scripts/rattle/translator/audit/script_paths.py) extended the strict build to `bald-script-text`. Its Unix byte constructors use type-qualified calls with a local trait import. The translator checks each resolved method before and after the edit and compares the complete qualified Rust MIR in library and test configurations. This preserves the distinction between the borrowed `OsStr` and the owned `OsString` made from an existing vector.

Run `run-hnq93u` matched 64,513 inputs twice in Cargo, edited Rust and Rattle. Each emitted 7,931,806 bytes. The decoder left 47,720 inputs unchanged, replaced comment bytes in 514 and rejected 16,279. A separate classification found 47,356 prefixed paths. Nonempty borrowed views pointed into the original path and decoded buffers kept the input allocation on both success and failure. The client supplied a positive cached ancestry result, so these checks do not exercise filesystem ancestry queries.

### YAML token ownership

In `bald-llvm-yaml`, the parser moves the public `String` out of a scanner token and calls `into_boxed_str`. Some scanner fields are private. Rattle rejected the partial move across the crate boundary. The [translator](../scripts/rattle/translator/src/tail_fields.rs) now recognizes a fresh local with one field requiring cleanup and only `Copy` siblings. It checks the whole Rust MIR body for a single initialization and move, refusing other uses except preceding by-value field copies in the same block. The compiler evidence must agree for the library and test configurations. A separate existing rule handles tail returns with ordered cleanup.

The release probe `run-J9HyqR` passed MIR for all three libraries. The [audit](../scripts/rattle/translator/audit/yaml_release.py) compared both YAML source trees byte for byte with the originals, allowing just the consuming function in the scanner and its call in the parser. The hidden public function asks for inlining and returns the original string. Neither crate exposes an additional field or clones token data. No standalone symbol for the helper remained in the measured programs. A separate Rust test checked addresses with lengths 0, 1, 31 and 4,096.

The original Cargo release, the two edited libraries with Cargo’s original `memchr`, and the Rattle client each matched LLVM's 484 recorded walks twice, including the full error text and offsets for 301 expected failures. A second group covered 87 walks containing block scalars. All measurements checked every walk. Each run used 12 interleaved samples per build on one CPU, with 30 passes over the full corpus or 200 over the smaller group.

| Group | Rust with extraction, CPU ratio | Rattle CPU ratio | Rattle wall ratio |
| --- | --- | --- | --- |
| All | 1.016, 0.872 | 0.784, 0.852 | 0.783, 0.859 |
| Block scalars | 0.989, 0.906 | 0.811, 0.827 | 0.834, 0.803 |

Ratios are paired medians relative to unmodified Rust. The process includes input, parsing, formatting and comparison. The measurements varied under concurrent builds. They cannot isolate the cost of the move. The strict build reported no errors in the two YAML libraries. The 68 library diagnostics in `memchr`, 13 missing test macros and one unsafe processor feature call still prevent a verdict. The timing target is marked unproved.

### Initialized slice views

The [compiler adapter](../scripts/rattle/translator/compiler/initialized.rs) recognizes a shared slice of the real `MaybeUninit<T>` cast through two raw slice pointers to a shared slice of the same `T`. The [rewrite](../scripts/rattle/translator/src/initialized.rs) keeps the data pointer, length and source lifetime. It checks the constructor and all three methods in the generated helper, the binding of the input and the element type. It accepts a direct local outside macros. Mutable views, different element types and unrelated wrappers remain outside the rule. The caller still has to initialize every element it exposes.

The locked `itoa` 1.0.18 library passed MIR. The [client](../scripts/rattle/translator/audit/decimal_keys.py) checks that the conversion and helper are the only edits, then copies `append_number` from [Bald's PE key builder](../crates/bald-pe-incr-model/src/keys.rs). Its combined reservation, lookup tables and specialized decimal formatting loops remain in place. Rust, Rattle and a Python oracle agreed on all 1,364,953 bytes in 65,556 rows, twice. The inputs cover all signed and unsigned 16-bit numbers, growing buffers at decimal boundaries, and 64-bit and 128-bit extremes. A preallocated key retained its address. The strict Rattle build reported ten errors, including the unsafe view helper and integer formatting. These results apply to an unproved executable. They do not measure formatting speed.

The [method pass](../scripts/rattle/translator/src/initialized/methods.rs) also handles the standard slice methods `assume_init_ref` and `assume_init_mut`. The [extension](../scripts/rattle/translator/src/initialized/slice.rs) uses the Rust dialect. A separate trial on the release copy of `bald-elf-crel` passed Rattle MIR after both shared calls acquired this extension. The trial followed the release survey and contributes nothing to its pass count.

The [generated client test](../scripts/rattle/translator/src/initialized/methods/tests.rs) compared Rust and Rattle on shared and mutable views, including a subslice offset, updates through the view, zero-sized elements and an empty range next to an uninitialized tail. It verified that the addresses and lengths stayed the same. Strict Rattle checking reports an unanswered proof for each accessor. The runtime comparison runs separately with proofs disabled. Each caller still owes the validity of all elements in the borrowed range.

### Slice-valued indexing

The [automatic rule](../scripts/rattle/translator/src/slice_output.rs) preserves the one-allocation row layout in `bald-ragged-table`. It translates the accessors and their callers together. The library, test configuration and downstream client had one, ten and six resolved bracket uses respectively. The test count includes the library use. Two assertions needed explicit messages to retain the original failure text.

The ordinary release test target passed. A separate [consumer](../scripts/rattle/translator/fixtures/ragged.rs) obtained a verdict and matched Rust twice, checking the order and sum for 3,840 positions. It covers empty rows, in-place mutation, duplicate visits, sparse sorting and dense row scans. The generated library changes its trait interface. Rust controls also check alias imports, a re-exporting crate, unchanged allocation addresses and single evaluation of a side-effecting subscript. A generic consumer requiring the old bound is rejected.

A different case arises when a local pair of offsets selects a subslice of `[u8]` or `str`. The [selector translator](../scripts/rattle/translator/src/range_index.rs) emits a Rust-dialect `.rt` module with explicit `SliceIndex` contracts. The implementation reuses the original `Range<usize>` conversion and delegates indexing to Rattle's library. The [strict comparison](../scripts/rattle/translator/src/range_index/tests.rs) passed for read-only and mutable access, an empty slice at the end, a two-byte character and writeback into the caller's array. Reversing the range conversion, returning an empty slice from `get`, or returning one from `index` each failed its corresponding proof. The rule preserves bracket syntax. It rejects direct calls to `Index` and `IndexMut`. Generic code relying on the original trait interface requires separate review.

The [typed ID tests](../scripts/rattle/translator/src/slice_output/tests/element_ids.rs) cover a third case. Three IDs select an element of a borrowed slice. Four of the six accessors come from a macro that also emits ordinary methods. Rattle accepted one local trait on a slice but could not choose among three implementations. Implementing the local trait on each ID instead preserved the original argument order and the unmodified indexing calculations. The generated trait module is an ordinary `.rs` file.

The Rust MIR comparison covered four library accesses and a fifth in test mode. The receiver's debug label changed from `self` to an ordinary parameter name. The types, reads, writes, calls, cleanup paths and panic text had to agree. A version that introduced a new block failed because it shortened an unrelated borrow. The separate checked Rattle executable matched Rust twice, including a trace of `1212` for receiver and selector evaluation on a read followed by a write. It exercised three distinct ID types, an in-place update and an index expression inside `println!`. An unrelated local macro named `println` was rejected.

### AArch64 address and TLS pairs

The [relaxation check](../scripts/rattle/translator/audit/aarch64_relax.py) takes the original bodies of three integration tests from `bald-aarch64-got-relax`. It also checks both instruction positions and both full and compact relocation records for every combination of three five-bit register fields. That gives 131,072 cases. It checks AArch64 encodings as data on x86-64 Linux.

The application survey `run-ujHZFP` supplied the six libraries. In `run-wrzq5L`, the audit accounted for one re-export of the forwarded iterator traits before the packed pass rewrote 24 initializations and one read. The Rust reference and separate unproved Rattle executable each ran twice. The tests passed with 124 matching address pairs and 3,968 eligible TLS loads. The strict build found pending proofs in `bytemuck` and the relocation iterator. It also found a missing Cargo dev dependency in the Rattle unit tests. This result covers the release implementation and the three integration tests.

The new release capture `run-DRqjs0` and comparison `run-PYb2su` reproduced all three tests, 25 packed client accesses and the same match counts twice. The [test dependency replay](../scripts/rattle/translator/src/reach/client/subset.rs) checked `bald-binary-read` against the recorded package, profile, features, source, label and probe. That library now reaches the test compilation without joining the six release inputs. The strict build still reported open library obligations, including iterator methods and casts.

### Private packed IDs

The [packed ID client](../scripts/rattle/translator/src/packed/tests/ids.rs) puts two nested, transparent `u32` IDs after one byte. Rust and Rattle agreed on 256 pairs of complementary values, including a swap and a default ID of `0x80000001`. The generated library and client passed a strict verdict. Size is nine, alignment is one and field offsets are one and five. The translator checks those facts against rustc before emitting a byte-aligned representation. Its [wrapper](../scripts/rattle/translator/src/packed/nominal.rs) converts through the original tuple constructors and native-endian integer methods. No unaligned references are needed.

Two direct `offset_of!` calls in ordinary functions produced number-to-pointer proof errors in stock Rattle. The positive fixture measures the offsets in constants, as the generated layout checks do. The result covers compile-time offsets. Runtime uses still need a separate verdict.

### ELF and Mach-O disk records

The [ELF check](../scripts/rattle/translator/audit/packed.py) covers eleven packed records. It checks 65,536 symbols at eight byte offsets, narrow fields, relocation errors and 26 rewritten client sites. Original Rust and unproved Rattle matched twice. The optimized accessors each used one load or store and a return. Field types in the emitted library are different. Resolved field operations, layout checks and a registry carried through re-exports cover the tested uses. By-value foreign calls and raw field addresses require separate work.

The [Mach-O client](../scripts/rattle/translator/fixtures/reach/macho.rs) exercises 18 layouts, 65,536 signed relocation cases, fixed-size names and version cutoffs. The [derive pass](../scripts/rattle/translator/src/procedures/materialize/order.rs) accounts for the order of 20 built-in methods in both Rust configurations. It checks complete method bodies across the narrow reordering. The application projection of the two required libraries passed MIR. The runtime output matched Rust twice. The strict build reported 57 unmet obligations in the projected dependency.

The [instruction audit](../scripts/rattle/translator/audit/macho.py) found the same unsigned extraction with two instructions before the return. For the signed addend Rust used one load and two 64-bit shifts. Rattle retained the mask, two 32-bit shifts and an explicit sign extension after its load. The source operations are unchanged. The bulk benchmark permits inlining and checks the optimized loops separately from a forced call to the reader.

Two repeated runs on the same binaries used 16 paired samples each. Each process calculated the same sum over 33,554,432 signed reads. The accumulator uses wrapping addition in both clients. The two forced-call CPU ratios to Rust were 0.818 and 0.820. Wall ratios were 0.825 and 0.822. The private Rust executable moved the field load to the caller, while Rattle passed a pointer. The bulk loop yielded the opposite result. Rust used packed shifts and sums on vector registers. Rattle unrolled four scalar reads with a scalar tail. Its bulk CPU ratios were 1.202 and 1.258 and wall ratios were 1.192 and 1.253. These are costs for the complete loops with their respective optimizers. They cannot isolate a single instruction or predict a whole Mach-O link.

## Exporting eight linker operations

The [export command](../scripts/rattle/translator/src/bridge/exports.rs) accepts named functions from the selected release graph. The function list belongs to the experiment. The translator checks the signatures and generates the ABI bridge and [temporary caller sources](../scripts/rattle/translator/src/bridge/exports/overlay.rs) without editing the production linker. The selection includes four hash functions, two section policy functions and two ordering functions. The [build audit](../scripts/rattle/translator/audit/owners.py) checks the original release inputs, dynamic symbol sets, static join inputs, library resolution and the identity of the callers.

In the first comparison, the five executables produced the same outputs for five shared-library workloads and a position-independent executable. The workload builds 256 or 8,192 exported symbols, varies the hash style and driver, checks a linker script, and resolves versioned symbols at runtime. The instrumented builds observed calls to all eight functions across the workloads. Compression with zlib and Zstandard, ThinLTO, full LTO, uncompressed relocations and i386 output also matched. Diagnostics matched for duplicate and undefined symbols, a missing file, an unknown argument and a bad object. The Rattle producers are unproved.

### Costs of the eight calls in complete links

The [workload](../scripts/rattle/translator/audit/owner_workload.py) times the whole linker in a separate pass from tracing and loading the result. It verifies every output. The BFD and LLD labels are Bald's driver modes. The script case inserts an output section and uses both hash tables. The executable cases use the same relocation sites as the RELR experiment below, but the eight exports are the only substitutions here. All remaining operations, including the RELR encoder, run in Rust. The [report](../scripts/rattle/translator/audit/owner_report.py) pools three trials of 16 paired observations per build. Absolute times are native medians. All ratios use unchanged Rust as the denominator. DSO columns are wall times with dynamically linked producers. The joined build contains the Rattle object.

| Workload | Workers | Native ms | Rust DSO | Rattle DSO | Joined wall | Joined CPU | Joined peak |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 256, BFD, both | 1 | 4.04 | 1.138 | 1.066 | 1.229 | 1.198 | 0.994 |
| 256, BFD, both | 2 | 5.37 | 1.096 | 1.032 | 1.155 | 1.136 | 1.009 |
| 256, BFD, both | 4 | 7.31 | 1.119 | 1.092 | 1.336 | 1.264 | 1.005 |
| 256, BFD, script | 1 | 4.73 | 1.096 | 1.061 | 1.309 | 1.269 | 0.996 |
| 256, BFD, script | 2 | 7.05 | 1.136 | 1.103 | 1.169 | 1.134 | 1.002 |
| 256, BFD, script | 4 | 7.06 | 1.073 | 1.174 | 1.343 | 1.260 | 0.993 |
| 256, LLD, both | 1 | 3.72 | 1.139 | 1.078 | 1.227 | 1.237 | 1.003 |
| 256, LLD, both | 2 | 5.52 | 1.064 | 1.083 | 1.167 | 1.138 | 1.017 |
| 256, LLD, both | 4 | 6.83 | 1.111 | 1.085 | 1.238 | 1.217 | 1.010 |
| 8,192, BFD, SysV | 1 | 9.67 | 1.056 | 1.024 | 1.124 | 1.124 | 1.002 |
| 8,192, BFD, SysV | 2 | 10.84 | 1.073 | 1.053 | 1.173 | 1.160 | 1.008 |
| 8,192, BFD, SysV | 4 | 10.89 | 1.087 | 1.073 | 1.133 | 1.057 | 1.008 |
| 8,192, LLD, GNU | 1 | 10.56 | 1.012 | 1.059 | 1.078 | 1.065 | 1.008 |
| 8,192, LLD, GNU | 2 | 11.51 | 1.045 | 1.024 | 1.066 | 1.078 | 1.011 |
| 8,192, LLD, GNU | 4 | 10.53 | 1.095 | 1.063 | 1.110 | 1.106 | 1.016 |
| 12,288 sites | 1 | 4.86 | 1.096 | 1.069 | 1.273 | 1.288 | 1.011 |
| 12,288 sites | 2 | 6.89 | 1.094 | 1.094 | 1.162 | 1.112 | 1.011 |
| 12,288 sites | 4 | 6.37 | 1.155 | 1.008 | 1.133 | 1.084 | 1.018 |
| 131,072 sites | 1 | 21.71 | 1.032 | 1.034 | 1.074 | 1.072 | 1.001 |
| 131,072 sites | 2 | 19.10 | 1.054 | 1.033 | 1.054 | 1.031 | 1.002 |
| 131,072 sites | 4 | 16.54 | 1.046 | 1.001 | 0.956 | 1.011 | 1.004 |
| 786,432 sites | 1 | 72.99 | 1.018 | 0.996 | 1.017 | 1.017 | 0.999 |
| 786,432 sites | 2 | 55.61 | 1.020 | 1.010 | 1.037 | 1.029 | 1.003 |
| 786,432 sites | 4 | 37.69 | 1.034 | 1.020 | 0.988 | 1.043 | 0.999 |

In all three trials the joined build took longer on every shared-library case and worker count. At 256 symbols the pooled wall medians ranged from 1.155 to 1.343 times native. At 8,192 they ranged from 1.066 to 1.173. Even the dynamic Rust control paid for the changed call boundary. Across the shared-library links the dynamic Rattle to dynamic Rust wall ratios ranged from 0.879 to 1.088. The two used the same caller image. The joined build uses a separately linked caller and includes Rattle's runtime. Whole-process comparisons alone cannot separate the effects of changed inlining, dispatch, startup or the producer code.

The [mapping check](../scripts/rattle/translator/audit/link_workload.py) collected 96 complete two-worker traces. It discarded and repeated 18 incomplete observations at worker exit. No completed trace reported a failed mapping operation. Peak resident memory is distinct from the address space reserved by the joined runtime. The latter adds a 256 MiB zero-initialized section in the eight-operation executable. The integration test counts are [below](#regression-coverage).

### Startup and repeated calls

The [matched-link experiment](../scripts/rattle/translator/audit/owner_latency.py) compares three operations with the same image order in a pair. A version query exercises startup without calling any of the eight exports. The other two operations link 256 and 8,192 symbols with both hash tables and the same driver options. Each link has to produce the reference bytes. The dynamic loader checks the initializer and every versioned and unversioned lookup outside the timed process. The shadow image checks the actual calls separately.

The [report](../scripts/rattle/translator/audit/owner_latency_report.py) pools three runs of 48 pairs per configuration. Each cell shows the median extra wall time in microseconds for the joined image over native Rust. For the last two columns the report subtracts the version difference within each pair before taking the median. Brackets give the middle half of those paired differences.

| Driver | Workers | Version | 256 symbols | 8,192 symbols | 256 minus version | 8,192 minus version |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| BFD | 1 | 138 | 695 | 1,025 | 688 [−243, 1,582] | 871 [−318, 2,287] |
| BFD | 4 | 218 | 1,075 | 1,495 | 937 [−427, 1,889] | 1,145 [−1,520, 3,948] |
| LLD | 1 | 170 | 707 | 1,237 | 518 [−94, 1,308] | 950 [−211, 2,613] |
| LLD | 4 | 254 | 1,071 | 321 | 862 [−340, 2,030] | −141 [−3,055, 2,255] |

The joined build incurred a median of six extra minor faults at startup. The version query includes driver work and printing. It estimates a fixed cost without isolating the runtime loader. Five BFD four-worker startup pairs had a zero CPU reading. Only the CPU comparisons involving those version samples omit them. All wall observations and all link measurements are present. The joined image took longer after startup adjustment in 97 to 101 of 144 small links in each group. The variation is substantial. The 256-symbol links called both C-string hashes, while the large links omitted both. This change of code path precludes inferring a per-symbol cost by dividing the timing difference by the increase in symbol count.

The [repeated-call client](../scripts/rattle/translator/audit/call_latency.py) measures the four paths inside long loops. It checks 29,257 records twice for each build and compares every timed result. The two dynamic cases have an identical caller. The joined client uses the full linker's Rattle object inputs and the same generated wrapper. These builds still have no executable verdict. Each CPU column gives median nanoseconds per loop iteration over 48 paired measurements, including amortized process costs. The last column gives a paired ratio. The ordering case calls both the section flag and ordering functions.

| Operation | Iterations per process | Native Rust | Rust DSO | Rattle DSO | Joined | Joined / native |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| GNU hash, 15 bytes | 3,000,000 | 14.84 | 13.54 | 23.41 | 23.97 | 1.621 |
| GNU hash, 96 bytes | 1,000,000 | 75.58 | 75.55 | 69.65 | 70.69 | 0.939 |
| GNU hash, 4,096 bytes | 24,000 | 3,303.96 | 3,321.85 | 1,791.56 | 1,809.73 | 0.544 |
| Flags and ordering | 1,000,000 | 165.91 | 150.04 | 119.37 | 119.07 | 0.728 |

The 15-byte joined loop cost a median 9.13 extra CPU nanoseconds per iteration and lost 47 of 48 pairs. The 4,096-byte loop saved 1,525 ns and won all 48. The joined and dynamically linked Rattle paths had paired median CPU ratios of 0.993 to 1.003. Joining alone does little for the short case. These results measure the generated bridge, caller and function together. The performance case for moving short-name calls individually remains poor.

## Linking real programs

The [overlay](../scripts/rattle/translator/audit/link/owner.patch) replaces the encoder that sorts and packs relative relocations during layout. It changes the ownership type through settlement and output in a temporary checkout. The other linker stages remain native and include the production readers, archive selection, parsers, resolution, scheduler, relocation and output paths. Every image executes a complete linker. Only the RELR library is automatically translated in the mixed images. The data exchange and allocator contracts are hand-written.

The [owner](../scripts/rattle/translator/audit/link/owner.rs) passes an exclusive site slice and receives opaque 24-byte storage on Linux x86-64. Only the producer interprets the vector. It lends immutable views and takes its value back exactly once on release. This relies on the tested aggregate and slice calling conventions, ownership transfer, absence of escaping borrows, and safety of cross-thread access. The separate hosted verdict above does not cover the exported entry points, native C ABI, whole linker, or final machine code. Joining the optimized object into the linker uses the stock compiler's unproved path.

The comparisons use an unchanged release linker, a Rust producer using the same dynamic interface, a Rattle producer using that interface, a statically joined Rattle producer, and a diagnostic build that records actual entry, view and release calls. Timings exclude the diagnostic build. The allocation and syscall experiments run separately. All source edits are confined to temporary test workspaces.

### End-to-end measurements

The [workload](../scripts/rattle/translator/audit/link_workload.py) links executables using archive members with 12,288 consecutive, 131,072 spaced or 786,432 consecutive relocation sites. Separate controls cover unpacked relocations, i386 output, full and thin LTO, zlib, zstd, execution and matching diagnostics for rejected inputs. The joined image uses a Rattle object compiled ahead of time. The dynamic Rust and Rattle images use the same ABI. The allocator meter and the producer trace are separate from the timings.

Each row pools three independent trials of 16 interleaved observations per image, with one worker per distinct physical core. Absolute values are native medians. Each ratio is the median of 48 paired values from [the raw measurements](../scripts/rattle/translator/audit/link_report.py). Peak memory is the maximum resident set of the linker process in MiB. The last three columns compare the joined build to native. The dynamic columns also compare to native.

| Sites | Workers | Native wall ms | CPU ms | MiB | Rust dynamic wall | Rattle dynamic wall | Joined wall | Joined CPU | Joined peak |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 12,288 | 1 | 4.29 | 4.17 | 14.82 | 1.107 | 1.110 | 1.098 | 1.096 | 1.002 |
| 12,288 | 2 | 6.55 | 7.51 | 17.09 | 1.110 | 1.031 | 1.094 | 1.075 | 1.005 |
| 12,288 | 4 | 6.52 | 10.19 | 17.06 | 1.098 | 1.071 | 1.147 | 1.092 | 1.011 |
| 131,072 | 1 | 20.38 | 20.24 | 39.01 | 1.095 | 1.048 | 1.020 | 1.020 | 1.001 |
| 131,072 | 2 | 18.53 | 27.93 | 39.81 | 1.045 | 1.081 | 1.054 | 1.010 | 1.002 |
| 131,072 | 4 | 14.60 | 31.83 | 42.10 | 0.990 | 1.045 | 1.048 | 1.034 | 1.000 |
| 786,432 | 1 | 65.90 | 65.73 | 63.10 | 1.005 | 0.991 | 0.995 | 0.996 | 1.000 |
| 786,432 | 2 | 54.69 | 90.11 | 65.94 | 0.983 | 0.968 | 1.012 | 1.004 | 1.002 |
| 786,432 | 4 | 36.29 | 90.74 | 69.11 | 1.020 | 1.017 | 1.074 | 1.054 | 1.007 |

All three four-worker trials showed a small-link slowdown in the joined build. The trial medians were 1.129, 1.147 and 1.131. The middle half of individual ratios ranged from 0.938 to 1.398. Results on larger links varied appreciably between trials. For example, the large four-worker trial medians were 1.100, 1.007 and 0.999. These samples cannot support a speedup claim.

On the small four-worker link, native and dynamic Rattle had median counts of 1,063 ordinary allocations, 67 zeroed allocations, 386 resizes and 970 releases, requesting 1,402,675 bytes. The producer used two allocations and 12 resizes through the host. On the first small-link mapping trace, native, dynamic Rust, dynamic Rattle and joined performed 22, 31, 35 and 26 mappings respectively. Each released six mappings explicitly. The CLI retains one settled relocation table until process exit. In the embedded test, all 32 producer results were released across 16 links.

### Separating startup and relocation packing

The [latency experiment](../scripts/rattle/translator/audit/link_latency.py) alternates a version query, the link with packing disabled, and the same link with packing enabled. Each trial uses each of the 24 orders of the four timed images twice. All modes use the same image order within an observation. Three trials gave 144 paired observations per workload. All actual links and version wall times are included. Seven version observations had a zero CPU reading on at least one build and were excluded only from startup CPU comparisons.

Times are extra wall microseconds for the joined linker over unchanged Rust. The last two columns use the difference between the packed and plain deltas **within each pair**. The [report](../scripts/rattle/translator/audit/latency_report.py) takes medians only after subtraction.

| Sites | Workers | Version | Plain | Packed | Change | Middle half of changes |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 12,288 | 1 | 110 | 575 | 548 | 43 | −874 to 1,073 |
| 12,288 | 4 | 179 | 664 | 976 | 434 | −1,621 to 3,638 |
| 131,072 | 1 | 101 | 1,131 | 436 | −922 | −5,159 to 2,745 |
| 131,072 | 4 | 173 | 830 | 754 | −262 | −3,906 to 5,303 |
| 786,432 | 1 | 144 | 799 | 1,174 | 1,012 | −9,985 to 9,030 |
| 786,432 | 4 | 152 | −726 | 685 | 824 | −8,716 to 12,507 |

The small plain links already incur a cost when no encoder call occurs. The packed control exercised the encoder and checked the settled stream. Every middle interval for the change spans zero. Switching packing also changes the relocation representation and output work. These observations cannot assign a fixed cost to the translated routine alone.

### Regression coverage

The [test runner](../scripts/rattle/translator/audit/integration.py) records the executable actually launched in each of seven suites. The [comparison](../scripts/rattle/translator/audit/integration_report.py) found the same outcome for all 1,133 cases in each of five images. Exactly one failed on each. The existing hidden-PIE partial-GC test expects a replacement route and observes a declined replacement on the second step. This also reproduces on the unchanged native linker outside tracing. The test remains a failure.

The second full run observed the selected linker in 1,058 cases. Of those, 1,057 passed, including eight with partial skips. Resolving the executable for temporary driver symlinks added the GCC LTO null-relink case. Another 65 had skip messages and no observed invocation. Ten had neither. Rechecking these 75 cases on every image gave the same result. The instrumented image observed the producer in 27 cases. An additional [GNU reference experiment](../scripts/rattle/translator/audit/gnu_reference.py) supplied an absolute path to GNU ld 2.44 in an isolated test copy. All 15 affected tests passed on each of the four non-diagnostic images, with three target-specific partial skips. These supplemental runs do not increase the original suite count.

The eight-function experiment repeated all seven suites on all five builds. The observed launches, failures, skips and 75 rechecks matched the RELR experiment. The diagnostic library called both implementations on real inputs and compared each result. It observed at least one exported operation in **1,041 cases**, of which 1,040 passed. Each case can exercise several operations. The counts below count cases once per operation, even if several linker processes used it.

| Operation | Cases | Operation | Cases |
| --- | ---: | --- | ---: |
| `array_type` | 1,007 | `default_order` | 1,034 |
| `elf_hash` | 725 | `elf_hash_cstr` | 7 |
| `gnu_hash` | 522 | `gnu_hash_cstr` | 490 |
| `name_flags` | 38 | `nonalloc_tie` | 457 |

The initial supplemental GNU run failed in the diagnostic launcher because it omitted the event log path. After fixing the launcher, all 15 cases passed on all five builds, including 15 with observed producer calls. Three cases still had target-specific partial skips. The separately recorded original results are unchanged.
