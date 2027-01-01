# bald-rattle

This standalone Rust tool generates Rattle compatibility packages for a subset of Rust on x86-64 Linux. The inputs are Cargo's actual build units and the original sources. It has its own Cargo workspace and lockfile. No model, package-specific patches, substitute dependencies or hand-written test replacements participate in translation.

**Correctness checks.** The [audit and completion backlog](../../../clanker-docs/rattle-audit.md) documents four previously silent behavior changes. Run `python3 audit/check.py` to check the refusals, positive rewrites and report lifecycle. This also requires the prebuilt Rattle standard library. Generation and MIR success alone cannot establish equivalence.

## What the translator produces

The primary output is `.rs` compiled by Rattle in its Rust dialect. Rattle translates this dialect before borrow checking, verification and code generation. Its ordinary verdict requirements still apply. A few generated support modules use Rattle directly. Native machine code linked from Rust or C has a separate trust boundary.

| Source | What we can check |
| --- | --- |
| `.rs` | Rust reference behavior, change-specific compiler checks and Rattle's regular build verdict. The file cannot contain inline Rattle contracts. |
| `.rt` with `#![dialect(Rust)]` | Explicit contracts and ghost code alongside Rust-style operations. |
| Native `.rt` | Rattle's own types, operations and specifications. Changes to arithmetic and ownership require review. |

Every generation records `source_forms` in `plan.json`. The `root_counts` entry counts Cargo library roots. For each package, `root` is the root file's form, `rs_files` counts ordinary Rust-dialect files and `rt_files` lists the other files individually. `rust_rt` and `native_rt` distinguish the dialects. A noncanonical header that mentions `dialect` is marked `unclassified_rt`. The inventory describes staged source under `src`, including disabled files and tests. It excludes the Rust reference copy. `support` lists shared generated dependencies and their users. For an export, `exports.json` records `producer_source` separately. See `probes.json` for actual front-end results.

Use `module_counts` for non-root `.rt` files. The corresponding `support_root_counts` and `support_module_counts` count shared libraries once per label. Under `native_rt`, `packages` lists packages with their own native files, `support` lists shared libraries with such files and `direct_support_users` lists the packages that name those libraries. A consumer can appear in both package lists. They describe direct dependencies only.

The [dialect comparison](../../../clanker-docs/rattle-feasibility.md#why-some-helpers-use-native-rattle) explains the choice for generic code. For example, the [slice helper](src/slice_start/start.rt) contains an inlined operation and the contract that relates its pointer to the original slice. The compiler can use that contract even if the length is zero. The [callback table](src/callbacks/table.rt) preserves a one-word key for a set of specialized callbacks. The [dynamic pointer helper](src/raw_views/view.rt) carries data and method-table pointers and checks the permissions needed to borrow the underlying value. The [shared vector library](src/vectors/registers.rt.in) implements operations such as packed byte comparisons with Rattle vectors. These modules are translator source compiled as part of the corresponding Rattle builds. Each remains subject to the proof requirements of a strict build. An imported C function has a different trust boundary. Its contract and the machine code that implements it require separate review.

The [dialect guide](https://github.com/anthropics/rattle/blob/3237c1496/rattle/tests/dialect/README.md) describes the file rules. The [native Rattle assessment](../../../clanker-docs/rattle-feasibility.md#what-does-native-rattle-buy) covers the tradeoffs. An application reported as mixed still uses rustc for parts of the executable. A run marked unproved measures observed behavior only.

Run `python3 -B audit/dialects.py` to compare the three file forms on Bald's power-of-two alignment methods. It builds one checked Rattle binary, calls the unchanged Rust library as a control, and verifies the outcomes of deliberate single-bit errors and a clean restoration. The written contracts and [proofs](audit/dialects/Lib.antt) are research fixtures. The translator does not infer them.

Run `python3 -B audit/pointer_distance.py` for the [signed byte distance comparison](../../../clanker-docs/rattle-feasibility.md#signed-pointer-distance). It checks both written contracts, the verdict of the executable, two reversed-contract failures, all ordered pairs of positions in one array and the machine code for each dialect.

## Running

Use Bald’s pinned Rust toolchain with `rustup component add rustc-dev`, the Rattle compiler at `3237c1496` and Bazel 9.3.1. By default the wrapper reads the compiler checkout from `/workspace/rattle/rattle` and stages builds under `target/isolated/rattle`. Set `RATTLE_TOOLCHAIN` to select another checkout. Staging copies the Bazel configuration (including proof settings) and links to the toolchain and source directories. It refuses stale configuration. The probe reads the original prebuilt interfaces for `//library/std`. To use an existing writable staging workspace instead, set `RATTLE_ROOT` to its path. This override receives generated targets and must have its own standard library interfaces. Driver paths are relative to this directory.

```sh
cd /workspace/bald-rattle/scripts/rattle/translator
./run plan bald-elf --release
./run generate bald-elf-x86-64
./run probe bald-elf-relr
./run build bald-elf-x86-64
./run test bald-elf-relr bald-wasm-room bald-x86-retpoline bald-arithmetic
./run compare bald-elf-relr fixtures/relr.rs
./run compare bald-x86-retpoline fixtures/headers.rs
./run compare bald-arithmetic fixtures/align.rs
./run compare bald-riscv-isa-implications fixtures/riscv.rs
./run compare bald-msvc-syntax fixtures/operators.rs
./run compare bald-itanium-demangle-ast fixtures/itanium.rs
./run compare bald-script-name fixtures/script_name.rs
./run compare bald-macho-section-name fixtures/section_name.rs
./run compare cty fixtures/c_types.rs --release
./run probe bald-binary-read
./run test bald-arm-errata
./run probe
```

The last three examples currently expose blockers and return nonzero. `plan`, `generate` and `probe` default to the workspace. Named commands select the requested packages together. Use `name@version` when more than one version occurs in the locked graph, for example `./run probe hashbrown@0.15.5 --release`. A version must match a selected package exactly. Use `--features=package/feature`, `--no-default-features`, `--all-features` and `--release` for Cargo configuration. The pinned Cargo and rustc APIs are unstable. The tool sets RUSTC_BOOTSTRAP for Cargo’s locked unit graph and target configuration queries, compilation of the compiler adapter and rustc expansion comparisons.

* `plan` inspects dependency eligibility only. Cargo selects target units, features, profile and edges. Cargo supplies offline, locked metadata filtered for the target. If some dependencies are absent from the offline cache, the adapter falls back to workspace metadata. Only packages selected by the unit graph are candidates for translation. Tests request Cargo’s library test units and include their dev dependencies. Active external target libraries are traversed recursively, using Cargo’s source paths and recording the full package IDs. External report keys use library target names. Multiple versions sharing a crate namespace, ambiguous test edges, renames, build scripts, proc macros and custom layouts can block generation. Planning leaves build scripts pending and does not run them. A package-only graph can differ substantially from the full workspace graph.
* `generate` stages source trees and runs the passes below. The content digest covers emitted sources and BUILD.bazel. Existing outputs are checked before reuse. An explicit generation request fails if any member of the requested closure is unsupported. A workspace survey retains individual failures and continues with independent libraries.
* `probe` checks interface generation and MIR lowering in dependency order. It exits unsuccessfully if a generated library fails or is blocked downstream. Proofs and tests are separate.
* `build` and `test` use Bazel with the checkout’s configured proof settings. Rattle also checks test code in some ordinary builds. The emitted configuration includes edition, features and debug assertions. Cargo profile information does not imply matching optimization, panic, LTO, overflow checking or other backend settings.
* `compare PACKAGE DRIVER.rs [--expect-exit=N] [--stdin=FILE]` compiles the original Rust libraries in dependency order and builds the same Rust 2024 driver against both implementations. The report records original and staged hashes per package. Each execution gets a fresh handle to the same hashed input snapshot when supplied. Each runs twice in a fresh empty working directory, in Rust, Rattle, Rattle, Rust order. Supply a trusted driver. The directories provide no sandboxing. The expected exit code defaults to zero. Signals fail. Successful drivers must leave observable output. All four runs must match byte for byte on stdout and stderr, and agree on relative paths, entry types, permission bits, file sizes and SHA-256 digests. Symlinks, special files and non-UTF-8 names fail the check.

  Inspect `comparison.json` alongside `invocation.json` for build commands, tool versions, source tree, driver and executable digests, stream summaries and output manifests. Check command status and `matched` before using the results. Effects outside the working directory, transient files, timestamps, ownership, timing and ordering between the streams are outside this comparison.

## Comparing the demangler

From this directory, use Python 3.10 or newer and zstd to prepare the committed corpora.

```sh
mkdir -p target
python3 -B audit/demangle_input.py >target/itanium.tsv
cp target/itanium.tsv target/dispatch.tsv
zstd -qdc ../../../crates/bald-msvc-demangle/tests/data/lld-link-23.1.1.tsv.zst >>target/dispatch.tsv
./run compare bald-itanium-demangle fixtures/demangle.rs --stdin=target/itanium.tsv
./run compare bald-demangle fixtures/dispatch.rs --release --stdin=target/dispatch.tsv
./run compare bald-demangle fixtures/demangle_bench.rs --release --stdin=target/dispatch.tsv
python3 -B audit/demangle_bench.py target/selection target/dispatch.tsv
```

The translator discovers these three adaptations automatically. It also checks for private callback tables, paired dynamic pointer wrappers and local union moves. Compiler evidence selects validators. Each validator checks its own preconditions before publication. Experimental changes and limitations appear on stderr and in `plan.json`. A failed check belongs in the translator's diagnostic report. There are no package-specific switches to select a different translation.

* The field extraction pass checks direct field moves with rustc in both ordinary and test configurations. The return path must have no intervening call or unrelated cleanup. The staged provider gains a hidden public consuming function that returns the original field and drops its siblings in declaration order. The original tree allocation transfers intact. The helper requests inlining. Stack use, addresses of moved siblings and machine code can differ. The rule does not cover custom destructors on the owner or arbitrary partial moves.
* The path pass qualifies absolute calls to root functions or modules inside inline `#[cfg(test)]` modules in Rust 2015 sources. The pass compares rustc library MIR and test MIR including constant data before and after rewriting. A failing assertion may print `crate::` where the source used `::`. The report counts these diagnostic changes. This check covers the selected configuration.
* The thread join pass retains the scoped worker and stack size under Rattle's abort-on-panic semantics. Rust panic propagation via unwinding is outside this comparison.

The first driver checks both Itanium spellings against the GNU and LLVM corpora and exercises six recursion depths. The public dispatch driver compares both entry points against Rust, including the distinction between rejection and a successful unchanged spelling. It checks the MSVC corpus against its expected LLVM spellings. Rust can take precedence over Itanium at this layer.

The benchmark driver runs both functions four times on each of 27,510 symbols. It consumes the returned strings through `black_box` and emits one aggregate. The timing script checks that result against the comparison report and uses the locked Cargo release graph, thin LTO and one codegen unit for the native measurement. It alternates 16 process pairs on one CPU after one warm-up per binary. Input, startup, allocation and teardown are included. Run it immediately after the benchmark comparison or pass the specific run directory.

## Comparing path components

```sh
./run probe bald-chroot --release
python3 -B audit/path_prefix.py "$(readlink -f target/selection)"
```

Both clients require strict verdicts. The first tests the prefix decoder with a stream checked against Rust 1.100’s Windows parser. To rebuild that reference on Linux, pass [`windows_prefix.rs` from the pinned Rust revision](https://github.com/rust-lang/rust/blob/0ef1bc386059596dada8fb65b50425aab2ea637a/library/std/src/sys/path/windows_prefix.rs) as a second argument. The audit verifies its digest before use. The other client calls `bald-chroot` under four root settings and compares raw path bytes and ownership with unmodified Cargo Rust.

To exercise the script reader with the same prefix decoder and linker root handling, run

```sh
./run probe bald-script-text --release
python3 -B audit/script_paths.py "$(readlink -f target/selection)"
```

The [client](audit/script_paths.rs) checks non-UTF-8 paths, NUL bytes, borrowed subslices, rebasing and ownership of decoded scripts. The translator recognizes the actual Unix extension traits through rustc. It brings the resolved trait into scope at the call and invokes the original constructor on `OsStr` or `OsString`. Library and test resolution and the qualified Rust MIR must agree. The client compares Cargo, the edited Rust script reader with Cargo's `bald-chroot`, and a strict Rattle build of both libraries with `rt_prefix`. It supplies the ancestry decision directly.

## Borrowing and moving enum variants

The [promotion check](src/promoted.rs) handles a body that declares one local constant initialized to a fieldless variant and returns a borrow of that constant. It names the variant in the borrow. It checks the two Rust compiler modes for the same resolved variant, the same promoted reference and an exact match of the remaining MIR. Compiler allocation numbers may change under a bijection that preserves bytes, relocation targets and references. The source edit preserves byte positions after the initializer. This does not introduce a static or an allocation.

The [boxed move check](compiler/owned_variant.rs) recognizes an immutable, owned parameter, a direct field of its boxed record and a single payload moved out of one variant. If the other branch uses the original parameter, the [generated branch](src/owned_variant.rs) checks the discriminant through a shared borrow and binds the payload inside the matching arm. There is no intervening code between those operations. The second pattern has a checked failure branch. The pass refuses indexing, repeated calls, packed fields and user-defined dereferencing. It rechecks the exact projections, binding and uses of the original value in both modes.

Run `cargo test --locked -- --include-ignored --test-threads=1 promoted:: owned_variant::` for the [promotion tests](src/promoted/tests.rs) and [move tests](src/owned_variant/tests.rs). The native comparisons use the isolated Rattle workspace. They run without proofs.

### Choosing between borrowed results

The [observer](compiler/enum_views.rs) recognizes a private method returning a local enum with two lifetimes, one borrowed field per variant and a shared `Deref` implementation. It requires concrete uses with `str` and `[u8]`. The [source pass](src/enum_views/source.rs) puts the two complete references in the generic argument list. Both original lifetimes remain covariant. The producer still has one body, including the original decisions about copying and decoding.

A generated trait names the borrow at each lifetime chosen by the callback. The type argument `&'static str` or `&'static [u8]` selects an implementation of this trait. It has no value at runtime. The resulting references use the original input and scratch lifetimes. The [comparison](src/enum_views/check.rs) checks both concrete layouts and the complete Rust MIR, accounting for the two specialized dereferences, both constructors, the associated types and the observed call arguments. The enum's private type name changes. The pass rejects exported enums and observed type identity queries. It makes no guarantee for external name inspection.

Run `cargo test --locked enum_views:: -- --include-ignored --test-threads=1` for compiler controls and a comparison of both storage locations on empty, Unicode, embedded zero and invalid UTF-8 input. The [fixture](fixtures/reach/enum_views.rs) counts calls to the generic method and checks buffer addresses. These cases require the isolated Rattle workspace for native execution.

### Blanket implementations for borrowed text and slices

Rattle cannot infer an unsized pointee for the type parameter in `impl<T: ?Sized + Trait> Trait for &T`. The [observer](compiler/ref_delegates.rs) checks for a local trait with a direct implementation for `str` or for `[T]` with the same trait on the element. Each reference method must call the matching trait method on the doubly dereferenced receiver with the original arguments in order. This includes the empty implementation of a marker trait.

The [translator](src/ref_delegates.rs) preserves the blanket and appends explicit implementations for the supported references. A macro can supply a header and a literal method body. The translator reads the body at its definition instead of invoking another macro arm. Rust would see overlapping implementations, so a separate control constrains the generic receiver to `Sized`. Both Rust modes check that the new methods select the right functions, match the instantiated MIR, and leave the rest of the crate unchanged. Neither the Rust dependency metadata nor the generated Rattle package narrows the original bound. The generated file is specific to Rattle's Rust dialect.

Run `cargo test ref_delegates::` for compiler controls and `cargo test ref_delegates:: -- --include-ignored` for the native comparison. The tests include a case where the same method name resolves to an inherent method only after the receiver becomes concrete.

### Making a `ToOwned` receiver explicit

Rust can infer the receiver in `map(ToOwned::to_owned)` from the iterator. For an iterator of `&OsStr`, the [translator](src/owned_item.rs) can emit `map(<::std::ffi::OsStr as ToOwned>::to_owned)`. It keeps the original trait path, including aliases, and preserves the function item. No closure or text conversion is introduced.

The compiler identifies the standard trait method and its actual receiver at each site. Supported receivers are `str`, slices with a single identifier for the element type, `Path`, `CStr` and `OsStr`. A site shared by library and test builds must resolve consistently. Both builds recheck the qualified item, lints, source reads and unoptimized typed MIR. Unknown types and macro expansions are outside this rule. Adding a receiver type shifts the compiler’s internal numbers for lint locations in later code, including nested closures. The [adapter](compiler/projection.rs) reindexes each location across the newly inserted type and path segments at the recorded byte positions. It keeps the owner and scope tree, and rejects a missing position or a lint root inside the new syntax.

Run `cargo test --locked owned_item:: -- --include-ignored --test-threads=1` for the compiler checks and a linked comparison including non-UTF-8 bytes.

### Passing a borrowed string to a generic trait method

The [call check](compiler/ref_flow.rs) handles a parameter passed straight through a qualified trait call. Rust can infer `K = str` for a parameter of type `&K`. Passing a reference to that argument gives `K = &str`. These cases can have different behavior, even if both compile.

For each proposed edit the compiler resolves both dispatch paths. Every intermediate method must remain the same and use the parameter only through shared copies or reborrows and a single forwarding call. Every use of the type parameter in local types, instructions, promoted values and terminators is checked. Dispatch can change only at the final method, which needs a matching checked reference delegate in the generated dependency. The [translator](src/ref_flow.rs) checks the content hash of that package and compares the complete caller MIR after rustc simplifies reborrows. The only permitted differences are a new shared borrow, the corresponding argument, and the first method type parameter.

Run `cargo test ref_flow:: -- --include-ignored` for the native and compiler controls. The rejection tests include type names, representation size, pointer creation and redundant calls.

## Checking error ownership

```sh
./run probe bald-error-core --release
python3 -B audit/error_views.py "$(readlink -f target/selection)"
```

The [audit](audit/error_views.py) checks the two release libraries, each helper's source, specifications and proof files, and the unchanged linker library. It tests the Rust dialect on a separate copy of each helper and checks the specific ownership errors. It then tries strict verification and runs the [same client](fixtures/error_views.rs) in optimized Rust and Rattle, checking exact output and drop counts. It also runs the four original linker tests. A failed proof stays visible even when the separate unproved runtime test passes. See [error ownership and context](../../../clanker-docs/rattle-integration.md#error-ownership-and-context) for the results and limits.

### Runtime type checks across crates

The [compiler adapter](compiler/identity.rs) follows Rust's instantiated calls, function items and trait implementations from `TypeId::of` and standard error downcasts. The [source pass](src/identity.rs) publishes the affected parameters in `identity.json`. Consumers check the dependency's content-addressed label, original source digest, Cargo package and features, then match its full definition path, generic parameter position and name. This includes argument-position `impl Trait`. A same-named method on another type has a different definition path.

Rattle asks for `Any` when computing a type identity. It requires `NotGeneric` for an error downcast because the runtime check distinguishes struct and enum definitions. A type with generic parameters can lose information under this test. The translator refuses known compound targets and unresolved projections. An exported generic query carries the restriction to callers. Only a parameter that Rust already knows to be sized and static can acquire a new bound.

Rust has no `NotGeneric` trait. The translator checks the Rust projection with an alias of the existing `Sized` bound. It substitutes Rattle's `NotGeneric` in that one alias after Rust checks complete. It compares the typed bodies for the library and tests at MIR optimization levels 0 and 3, keeping the index of each anonymous parameter while ignoring its compiler-generated display name. A changed method selection fails the comparison. Only Rattle can check whether the stronger target bound holds in a new caller.

The [slice index pass](src/closure_index.rs) inserts `: usize` on a plain closure parameter only when rustc selected that type for the argument of a standard slice `get` followed by an `Option` callback. The checks retain the lookup, callback and index binding in both configurations. No percent decoding or JSON implementation is supplied by the translator.

### Reading a C pointer

The [pointer pass](src/foreign_pointer.rs) accepts one private immutable byte-pointer declaration in a function-local `unsafe extern "C"` block, followed by a single load into an immutable local at function entry. It checks the source and the compiler's resolved symbol, destination, type and control flow. It compares all remaining release MIR in the library and tests. Mutable slots, address-taking, extra references and symbol aliases fall outside this rule.

The emitted Rust-dialect code calls a zero-argument C function in place of that load. On x86-64 Linux the [object check](src/foreign_pointer/host.rs) requires the exact GOT load, pointer read and return, including a single relocation to the original symbol. The caller keeps its original null check, pointer lifetime assumptions and use of the bytes. The package carries the accessor source, checked archive and `native.json`. The C declaration, loader and validity of the pointer remain trusted.

```sh
cargo test --locked -- --include-ignored --test-threads=1 identity:: closure_index:: foreign_pointer::
python3 -B audit/diagnostic_clients.py "$(realpath target/reach/bald)"
```

The [clients](audit/diagnostic_clients.py) require a complete release survey with successful MIR probes for their selected closures. They exercise typed cause chains, both metadata policies and direct and dynamic-loader launches with Unix byte names. The comparisons check output and diagnostics against Cargo and inspect the linked getter's reference to `program_invocation_name`. The queue dependency still needs a foreign contract. The runtime checks cannot certify these calls.

## Comparing YAML token ownership

```sh
./run probe bald-llvm-yaml --release
python3 -B audit/yaml_release.py "$(readlink -f target/selection)"
```

The second field extraction rule accepts a fresh owner with one field that needs cleanup. All siblings must be `Copy`. Only preceding by-value field reads in the same basic block are allowed. The compiler must establish the same move and usage in the library and test configurations. The audit checks the two source edits, runs the strict dependency checks and compares the three optimized clients with all 484 LLVM walks. The separate Rattle runtime target is unproved.

## Generating native imports

From the translator directory on x86-64 Linux, run

```sh
./run bridge audit/arenas/bridge.rs
python3 -B audit/discard.py
python3 -B audit/arenas.py
python3 -B audit/mappings.py
```

The [bridge generator](src/bridge.rs) reads a dedicated Rust shim and prints JSON with Rattle declarations, the source digest and the symbol names requiring review. The file stem is the Rust module name. It accepts safe public free functions, integer and boolean scalars, scalar slices, and opaque handles with explicit destruction. A returned slice needs one unambiguous input borrow. The tool rejects raw pointers on the public surface, tuples, generic functions, explicit lifetimes and mutable reference results. The private C interface stays in the shim.

With a private `#[link(name = "host")]` block, place the implementation in a sibling `host.rs`. The generator matches direct C exports and emits signature assertions for Rust, record layout checks and Bazel rules. Supported records have a plain C representation and named scalar fields. The example harness builds the host against Cargo release artifacts and checks the implementation, source inventory, generated checks, foreign assumptions, client and BUILD template against a separate review file. Any change requires inspection. Callbacks need their own executable experiment because stock Rattle excludes them from a verdict with foreign assumptions.

The single-file check without a linked native host is syntactic. Bazel builds the Rust shim against the declarations. The [audit helper](audit/bridge.py) checks the source and a separately reviewed set of imports, and each test checks its verdict's foreign assumptions. Review implementations, ownership and the C ABI when changing a shim, even if the names are unchanged. The generator never adds axioms to a build.

For a boundary carrying pairs, run `./run bridge SHIM.rs PRODUCER.rs`. The [pair generator](src/bridge/pairs.rs) expects an isolated Rust 2024 module of free functions with one public producer returning `Vec<(T, T)>` through a tail `.collect()`. The shim must expose one boolean acceptance function taking `&[[T; 2]]` with the same supported scalar. The producer body cannot contain explicit returns, macros or `?`. The translator checks the standard iterator methods and vector elements with rustc in library and test configurations.

The JSON includes both input digests, generated source under `pairs.module` and `pairs.shim`, and the generated shim digest. The command leaves the inputs untouched. The caller must stage both outputs together and pass the packed vector as a shared scalar slice. Each pair contributes two consecutive words in field order during collection. The shim rejects odd lengths and borrows the pairs with `as_chunks`, without allocating a second buffer. Review the client separately, including how it handles rejection.

The [page-discard test](audit/discard.py) uses the production Linux range planner and the native discard method from the working tree. It checks the Rattle plan against the original Rust plan before granting access to real mappings. The Rattle output iterator emits alternating address and length words to fit the Rust import ABI. The native test host checks the layout of its own tuple type, borrows those words as pairs and runs the existing pool branch. This audit uses sparse temporary files and strace. It requires 4 KiB pages. The audit selects the planner source and passes it to the pair generator.

## Final methods and mutable text

Run these in the translator directory.

```sh
./run test either --release
./run compare either audit/either/client.rs --release
./run compare either audit/either/overrides.rs --release
./run compare either audit/either/dispatch.rs --release
./run compare either audit/either/perf.rs --release
python3 -B audit/either_bench.py target/selection
cargo test --locked forward:: -- --include-ignored
```

The two older audit commands call the normal translator. No script selects pieces of Either or edits a client. The library and test configurations of the Cargo dependency retain 24 and 25 overrides of final standard methods respectively. The translator recognizes these standard traits by rustc identity. The method bodies move to companion traits. Resolved calls follow them, including calls through a generic parameter, an alias or a function pointer. A String destination keeps its buffer when cloning into the same variant. Only supported payloads have adapters. The default methods stay available on standard Rust receivers. If an adapter would hide an override on a nested receiver, the concrete dispatch check blocks the comparison.

For a return type like `impl Iterator<Item = &str>`, a selected forwarding bound must hold for its hidden implementation. The [standard adapters](src/forward/iter.rs.in) cover `Map` and `FilterMap` on a shared slice iterator. Both keep the original function or closure. The corresponding reverse adapters require `DoubleEndedIterator`. The standard `FromFn` source also qualifies for forward iteration. It has no inner iterator whose specialized behavior could be lost. The [linked client](src/forward/tests.rs) checks laziness, borrowed items, exhaustion and a subsequent item after `None`. Wrapping a custom iterator in `filter_map` is outside this rule because forwarding to the standard implementation could hide a specialized operation on the input. The independent-provider tests exercise both accepted and rejected cases.

The compiler adapter records different receivers for a named type, a shared reference to it and a mutable reference to it. Each override belongs to its own receiver. The [two-crate writer test](src/forward/tests/references.rs) gives the owned writer, borrowed writer and ordinary `write` methods different effects. It checks concrete dispatch as well as the result of direct, qualified and generic calls. Deeper reference chains remain unsupported for declaring overrides.

The [compiler adapter](compiler/forward.rs) also inspects concrete Rust instances before MIR inlining. This catches default calls through library internals even where a source-level type is an associated type. A library build checks its current instantiations. Use `compare` for each downstream program. Its report includes the pre-translation and post-translation check of override counts by type definition and method. Missing adapters, opaque receivers without visible companion bounds, unresolved uses and incompatible edits stop the build. These checks cover the Rust form of the transformation. The Rattle compiler, proof checker and output comparison check the final program separately.

Bounds follow the implementation rustc selected and the arguments it supplied for that implementation. For example, forwarding `clone_from` on a wrapper may require a companion bound on only its second type parameter. Calling `clone` alone leaves both parameters unchanged. The [dependency pass](src/forward/defaults.rs) looks for concrete types supplied to those parameters before it emits their defining crates. For a nongeneric local type it can supply the standard behavior only if rustc selects the provided `Clone::clone_from` in both ordinary and test builds. An explicit override on a `Copy` type still runs. Missed requirements surface in the subsequent type and dispatch checks.

The [alias pass](src/test_paths/aliases.rs) translates absolute Rust 2015 paths to local types when both builds resolve the same target. Removing a glob from an empty module also requires matching machine-applicable compiler suggestions. The comparison report records when the original registry dependency uses Cargo's `--cap-lints=warn` policy. Workspace and generated code retain their own lint checks.

Mutable string access has a restricted API. It borrows String storage and supports ASCII case changes without exposing a resizable owner or writable bytes. The original AsRef and AsMut propagation checks survive specialization. Arbitrary mutable str operations and arbitrary unsized owners remain unsupported. Pin projections require a check of the expanded field mapping and resolved operations. Rattle checks the pinned fields. The generated iterator proofs use the standard library's permissive step contracts. They do not prove that Rust and Rattle return the same sequence.

For a leaf from the Cargo registry that Cargo refuses to test in the workspace because of dev-dependencies, `test` also tries the selected library graph with no added dependencies. Both compilers must execute the same nonempty set of successful unit tests. The result is in `registry-tests.json`. This does not exercise an external package's additional features, integration or documentation tests.

### Counting and extending collections

On this Rust toolchain the default `Iterator::count` uses `fold`. A resolved `.count()` on a concrete type with an optimized fold goes through that same body. Calls share one counting closure per receiver and arithmetic policy. Checked callers retain overflow detection. Unchecked callers use wrapping addition. A user override of `count` takes precedence. The syntax pass can edit operands of standard equality assertions and rejects an arbitrary macro around a count.

The [Extend pass](src/forward/extend.rs) follows a local implementation chain only when the concrete input iterator has a selected fold override. It preserves the generic implementations for other inputs. The generated companion keeps the destination's original method bodies, including the point at which they convert the input, inspect the size hint and reserve storage. Supported chains use `map`, `copied` and `for_each`. Passing an adapted iterator to unrelated code, observing its type or duplicating a local static stops the translation. The compiler checks concrete override counts separately for the ordinary build, the available tests and each comparison client.

Run `cargo test --locked locked_delegating_collections -- --ignored --nocapture` to exercise the dispatch and private slice-parameter passes on a real dependency closure. This needs the registry package's locked test dependencies in the local Cargo cache. Cargo compiles both source trees in release mode with separate targets. The harness verifies source identities, features, profiles and dependency edges and runs each test executable twice. This check uses rustc. Run `cargo test --locked forward::tests::extend:: -- --include-ignored` for the focused Rattle comparison.

### Private functions over borrowed names

The [specialization pass](src/family.rs) handles one private root function with a `?Sized` type parameter, a private enum of immutable borrows and one consuming method. It generates a private Rust-dialect module for each observed concrete argument. All other parameters stay generic. The [compiler check](compiler/family.rs) finds direct calls by resolved definition. It accepts `str`, `OsStr`, `[u8]` and `Path`. Exported and indirectly called functions, mutable fields, macros and nested definitions fall outside this rule.

The check compiles the original and specialized bodies together. It compares variant fields, concrete Rust layouts and the instantiated operations of each function and nested closure before and after optimization with MIR inlining disabled. The layout comparison ignores only the nominal randomization seed and rejects builds with randomized layouts. It checks the full input and output MIR inventories against this joint compilation, changing just the resolved call operands and matching monomorphization references. This runs in library and test modes. Changing the private type seen by an arbitrary generic function can change the result of a type query, so the pass only accepts changes to callback arguments on the standard `Iterator` and `Option` APIs. It assumes iterators implement their documented callback behavior. Programs that inspect the compiler-generated names of callback types are outside the comparison.

The [OS collection pass](src/bulk/collect.rs) recognizes the standard `FromIterator<&OsStr>` implementation for `OsString` over arrays and default-allocator vectors. Its [Rust-dialect implementation](src/bulk/os_collect.rs.in) preserves the standard push loop. The translator compares its optimized typed Rust operations to the standard implementation and checks every caller after resolving the original call. The two rules compose in Bald's [input search](../../../clanker-docs/rattle-integration.md#input-search).

```sh
cargo test --locked family::tests:: -- --include-ignored --test-threads=1
cargo test --locked bulk::collect::tests:: -- --include-ignored --test-threads=1
```

### Borrowed lookup keys

The [lookup pass](src/query_ref.rs) handles a closure that takes a shared byte slice or string, queries an external concrete container through an inherent generic method and copies an integer from an `Option`. An extra borrow keeps the query parameter sized. The implementation checks that Rust resolves both controls to the actual method and substitutions. It compares the two optimized x86-64 Rust operations in one object, including relocation sites, symbol identities, types and addends. It also checks the typed callers, accounting for one new shared reference and the changed method argument. A difference in either check blocks the rewrite.

These controls cover this compiler and target. Whole-module optimization may still share code differently. The [debug string client](audit/debug_strings.py) checks the generated byte lookup in Rattle with the real hashing, allocator and byte search dependencies. The [input selection client](audit/input_selection.py) combines the isolated search examples with the original Wasm input module.

```sh
cargo test --locked query_ref::tests:: -- --include-ignored --test-threads=1
python3 -B audit/debug_strings.py "$(realpath target/reach/bald)"
python3 -B audit/input_selection.py "$(realpath target/reach/bald)"
```

The two Python commands require a completed release application survey containing MIR passes for those libraries and their dependencies. They keep the strict dependency diagnostics separate from their runtime results.

### Parallel call sites

The [slice pass](src/slice_forward.rs) recognizes a shared slice binding, a mutable slice field or an explicit mutable range borrow from a local array or slice. It checks the two forwarding bodies and resolves the unique peer that calls the same trait method with the same arguments. A field gets an explicit reborrow so the original reference remains usable on return. For `&mut jobs[..count]` it leaves the entire argument in place and changes only the method. The [compiler check](compiler/slice_forward.rs) distinguishes built-in range syntax from user macros and rejects custom indexing. For a shared slice binding, `par.iter(parts)` can become `par.into_iter(&*parts)`. The compiler checks the original built-in reborrow and the complete path to the terminal trait method. It also compares unoptimized caller MIR for these edits because optimization can make a shared reborrow indistinguishable from copying the pointer. The same check for lint locations accounts for just the two nodes of each inserted reborrow. Existing borrows and ranges remain in the comparison.

The [capture pass](src/closure_fields.rs) borrows the precise shared `dyn Fn + Sync` field before a closure, preserving the field's lifetime and leaving the containing record's thread-safety requirements alone. Both passes compare optimized typed Rust bodies with MIR inlining disabled. The capture comparison omits lexical scopes and debug bindings. The slice comparison replaces only the verified function operand and matching monomorphization references.

```sh
cargo test --locked slice_forward::tests:: -- --include-ignored --test-threads=1
cargo test --locked closure_fields::tests:: -- --include-ignored --test-threads=1
python3 -B audit/parallel_clients.py "$(realpath target/reach/bald)"
python3 -B audit/veneer_routes.py "$(realpath target/reach/bald)"
```

The [veneer audit](audit/veneer_routes.py) checks the original and generated routing sources, requires both sets of caller MIR comparisons and verifies the dependency graph and C binding re-exports before linking a client. It exercises first-use order and last-write precedence with empty partitions and both sides of the parallel threshold. The [client](fixtures/reach/veneer_routes.rs) computes its expectations directly from the input periods. These executable tests use the existing unproved queue helpers and make no claim of race freedom.

## Library and iterator adaptations

The [associated default pass](src/projection.rs) handles declarations such as `Row<R, O = <R as Reader>::Offset> where R: Reader<Offset = O>`. A private module supplies one blanket implementation of a projection trait. That makes the default depend only on `R` while retaining the original equality. The [compiler adapter](compiler/projection.rs) follows both paths to the same associated type, compares each typed Rust MIR body, constant and promotion by stable fingerprint without source spans, and checks source locations separately. Both library and test builds must agree. Each comparison runs once with exact paths and again with the source directory mapped to `/bald-source`. The published digest uses the latter so Rust's `TestDesc::source_file` does not embed the scratch directory. `remapped_records` counts the affected records. Only unchanged files that both compiler inventories omit may be left out of the token scan. The rewrite adds a trait bound. Rattle can still reject a consumer when an associated type has multiple paths to the same implementation. Run `cargo test --locked projection:: -- --include-ignored` to check separate Rust and Rattle callers and the negative cases.

When a required trait method refers to a record with the same associated default, separate helpers can make two identical types look different to Rattle. The [shared equality pass](src/projection/equality.rs) retains the original projection as the default. It spells the equality as `(): Same<<R as Reader>::Offset, O>` with a single implementation for identical types. A nested record that needs Rust to infer the equality from a bound can still require its own projection helper. The same Rust checks cover both forms.

A [separate pass](src/projection/cycle.rs) handles a recursive storage trait. Its stack must contain rows, and each row stores a collection chosen by the same trait. The [compiler adapter](compiler/assoc_cycle.rs) follows both associated types, both records and their implementations. A single blanket implementation supplies the collection through a supertrait. The generated records take an extra `PhantomData` type argument without adding a field. Type aliases keep the public parameter lists and defaults. The nominal names visible to `type_name` and symbol names can change. This translation targets a closed application. Every storage implementation needs its own check, including those in other crates or in the comparison driver.

The [unwinding fixture](fixtures/gimli.rs) uses both heap storage and a caller-defined array, checks overflow and underflow, and reuses the context after errors. It also checks that converting a borrowed DWARF result to its owned vector retains the allocation. Run `./run compare gimli@0.34.0 fixtures/gimli.rs --release` for the stock compiler comparison.

The [bound pass](src/bounds.rs) handles two cases. It writes an inherited `DoubleEndedIterator<Item: ...>` constraint on `::core::iter::Iterator` and keeps the original double-ended requirement. For a local method whose implementation uses a supertrait of the caller's declared bound, [rustc](compiler/bounds.rs) must identify one matching supertrait with the same normalized arguments. The declaration remains the public contract. Both changes require re-resolution, matching source locations where observable and a comparison of the qualified Rust MIR.

The [associated lifetime pass](src/bounds/outlives.rs) takes rustc's inferred outlives predicates for a local record and instantiates them at the impl. It can make `Provider::Value: 'a` explicit without requiring `Provider: 'a`. Both configurations must agree on the original field and the resolved predicate. The focused example includes an implementation whose generic names differ from the declaration.

A default method that forwards `Self` to a function under the same inherited tuple equality can lose that equality in the dialect. The [tuple pass](src/bounds/pair.rs) introduces a hidden, empty blanket subtrait for the `Sized` receiver, naming it in both bounds. The method stays on its original trait, and neither body changes. This adds a public name for a public trait. Rust must resolve both instances of the equality to the original associated type and preserve qualified MIR. The concrete example's strict Rattle build still reports competing trait evidence. Its runtime comparison is explicitly unproved.

A method that delegates by value may need to name a trait argument that appears only in a bound. The [projected call pass](src/bounds/calls.rs) asks [rustc](compiler/bounds.rs) which local trait, associated type and method were selected. For a two-input delegate with a unique matching constraint it changes `self.pick(rhs)` to `<Self as Pick<T, Order<SelfType, T>>>::pick(self, rhs)`, copying the written bound. Both configurations must identify the same declarations. Each one separately checks the definition hashes, trait substitutions, complete qualified MIR and observed caller locations. Receiver adjustments, calls through an intermediate value and ambiguous constraints are outside this pass.

The [slice forwarding pass](src/slice_receiver.rs) handles one method on an unsized receiver when the implementation does nothing except pass on a mutable borrow. It names the resolved inner method on `&mut [T]`. The same receiver place, destination, operands, call count, control flow and unwinding edges must survive in Rust MIR. A macro requires matching evidence across its expansions. Methods with extra work or explicit inlining controls are excluded. This preserves the original sorting implementation, cached keys, choice of index width and swap order.

The [default pass](src/defaults.rs) copies a local trait default into a slice or string implementation when the original instantiated method agrees with the explicit one, including the checked closures and promotions. It also handles associated functions without a receiver. The compiler compares literal array repeat counts and non-generic block-local helpers, including their signatures, bodies and direct call sites. A local `macro_rules!` must have matching compiler token trees and delimiters, with every expanded closure and operation still checked. Taking a helper's address, referring to it from a closure, defining local state or changing an inherent method call fails generation. A library with native pin or text adaptations also contains `rust-reference/src`, the Rust source checked before the native changes. The dispatch dependency's companion source lives in `rust-reference/rt_dispatch.rs`. Both are outside the library compiled by Rattle.

The [OnceLock pass](src/once_eq.rs) accepts direct `==` between two resolved standard locks. Both operand borrows must happen before the first read. The generated function then reads the left lock followed by the right lock and compares the two options. The [adapter](compiler/once_eq.rs) checks the optimized Rust implementation against the pinned standard library. Reference comparisons, a custom equality method and other operators are outside this rule. Runtime behavior depends on Rattle's own lock operations.

The [slice cleanup pass](src/drop_slices.rs) keeps an unobserved raw slice as a pointer and element count until destruction. A tail guard advances before each drop so Rust can clean up the remainder during unwinding. No backing allocation changes hands. Tests exercise panic paths in Rust, zero-sized items and trivial destruction. Rattle still aborts on panic and has open proof obligations for the raw operations. The separate [ownership experiment](audit/box_slice.py) reports both the strict proof failures and any unproved runtime comparison.

For a pointer made from an explicit reborrow such as `&mut **self`, the compiler must resolve the same dereferences, input argument and associated element type on both sides. A borrow from a temporary could shorten the owner's lifetime. The pass refuses it.

The [box pass](src/box_slice.rs) recognizes a whole Global slice allocation entering a box, including a single-use raw pointer or a nested slice constructor. A box can yield a thin pointer through the inherent pointer cast or an explicit cast to a mutable pointer with a sized target. The helper consumes the box and extracts the buffer from its vector without reading elements or borrowing them to recover the pointer. The original thin cast stays in place.

For `Box::leak` on a slice, the [compiler adapter](compiler/box_slice.rs) checks the allocator against the standard box's actual default. The helper consumes the box, takes its vector apart and returns a mutable slice using the original pointer and length. The leak transfers responsibility for recovering the allocation to the caller. The tests cover empty slices, zero-sized elements and destructors. The pass leaves custom allocators alone.

The [typed pointer pass](src/box_slice/locals.rs) also handles adjacent single-use locals that retype a boxed slice through a raw slice pointer and immediately rebuild a box. It carries the original element count through the cast. When the source constructs a new mutable slice with a computed length, it keeps that expression and the original borrow. Rustc checks bindings, types and uses in library and test configurations. Escaping pointers, extra observations of the wide pointer and casts produced by macros are unsupported. The caller is still responsible for element validity, ownership and layout.

For `assume_init_ref` and `assume_init_mut` on a slice of `MaybeUninit<T>`, the [method pass](src/initialized/methods.rs) keeps the original call and imports a [Rust-dialect extension](src/initialized/slice.rs) in the innermost block. Rust still selects its inherent method. Rattle uses the extension to reborrow the same slice. The rule checks the actual inherent definition, the element type, access and receiver adjustments in normal and test builds. It rejects const contexts, macro expansions and indirect receivers such as vectors. The caller must have initialized every element in the borrowed range. Both proof obligations remain open.

`initialized-methods.json` records the calls and the extension digest. To exercise the Rust and Rattle checks, including the expected strict proof failures, run

```sh
cargo test --locked -- initialized::methods:: --include-ignored --test-threads=1
```

The [initialized slice pass](src/initialized.rs) replaces a double raw slice cast of a direct shared local when rustc resolves the elements to `MaybeUninit<T>` and the corresponding `T`. A caller that reborrows the initialized range must guarantee validity. Compare the actual PE section key appender and decimal formatting with Cargo and Python by running

```sh
./run probe itoa --release
python3 -B audit/decimal_keys.py "$(readlink -f target/selection)"
```

## Borrowed byte inputs

Rattle accepts `H: ?Sized + AsRef<[u8]>` in many declarations but cannot instantiate `H` with `str` or `[u8]`. In particular, a call through `Into` can fail at the consumer. Returning a view borrowed through a temporary extra reference can also fail the lifetime check.

For a public function with a named shared borrow, the [byte input pass](src/borrow_input.rs) can make the reference itself the generic parameter. Its private [Rust-dialect trait](src/borrow_input/views.rs.in) returns the bytes with the lifetime of the original borrow. A slice returns itself, a string calls `as_bytes` and a sized pointee calls the original `AsRef<[u8]>` implementation at each original view site. No data is copied. A matching `From<&'a H>` conversion and direct forwarding calls can be rewritten together.

A function with one input can also elide its lifetime when it returns a reference or a view with a single `'_` parameter. The translator names that lifetime on both sides of the signature. A [unique input](src/borrow_input/unique.rs.in) can supply one `AsMut<[u8]>` conversion directly in the return expression, optionally as the argument to a constructor. A mutable slice passes through unchanged. For a sized pointee the original conversion runs once. Repeated conversions, loops and closures are outside this rule. A client that relies on an implicit reborrow may need an explicit `&mut *r` since the new generic takes its argument by value.

The checked client exercised empty slices, repeated writes through fresh borrows, addresses within a vector and a custom conversion that returns an interior slice and increments a counter. Rust and Rattle agreed twice with a strict verdict. This checks those generic inputs. A public unsized wrapper with its own trait implementations and a boxed representation requires additional work.

The [compiler inventory](compiler/borrow_input.rs) identifies the standard trait and every use of each parameter. It compares the exact conversion and forwarding sites after the edits under library and test configurations. Another use of the parameter or a different configuration can prevent the edit. The [tests](src/borrow_input/tests.rs) check borrowed results after return and an `AsRef` implementation whose first and second calls return different slices.

This changes the public generic signature. The supported calls infer the parameter from a shared reference to a string, slice or sized byte source. Explicit pointee type arguments, other unsized types and mutable reborrows require review. The [private byte view rule](src/byte_view.rs) still applies only when every caller already passes a byte slice. It runs first.

## Private transparent slice wrappers

The [compiler adapter](compiler/borrowed.rs) and [source pass](src/borrowed.rs) handle a shared reference to a private, transparent tuple struct with one unsized integral slice field. The generated struct holds a borrowed slice and carries its lifetime. Converting the old constructor to a tuple constructor reuses the existing borrow. This preserves the nominal type and requires no allocation. The pass checks the Rust reference and value layouts, including the ABI representation, and checks the expansion count of edited type fragments. It compares resolved calls, field uses and source observations under the library and test configurations. Foreign signatures, escaping field uses and incompatible type or macro contexts require separate support. Caller obligations on the original data still apply.

## Public transparent slice views

For a public, transparent record with one private unsized integer slice, the [view pass](src/named_view.rs) can represent a shared reference as a lifetime-bearing value. The value stores the same borrowed slice. It introduces no allocation or copy of its elements. The [compiler checks](compiler/named_view.rs) identify the original slice conversion, representation, field accesses and delegated operations in both Rust builds. Where the source relies on a reference comparison, the pass checks the original comparison method before adding a forwarding implementation. The Rust comparison uses a local witness for the target's `DerefUnsized` trait.

This changes the public Rust type. Each [consumer](src/resolve/named_view.rs) needs the checked metadata for that exact translation, including through renamed and transitive dependencies. A client that needs a different qualified Rust MIR still fails. Existing preconditions on unchecked constructors still apply. The [linked test](src/named_view/tests.rs) checks that a view and an independent caller see the same storage.

## Concrete mutable slice calls

Rattle can represent a mutable slice argument even when the inferred Rust parameter `T = [u8]` of `&mut T` is rejected. The [Rust observer](compiler/slice_calls.rs) identifies direct calls to a local function or inherent method with just one type parameter, including the implicit parameter of `impl Trait`. The [specialization pass](src/slice_calls.rs) keeps the generic definition, adds a private copy for each qualifying integral slice and redirects only the confirmed calls. The copy can qualify parameter methods through the original trait to prevent an inherent slice method from taking precedence. It adds no trait implementation.

The same pass can specialize a shared `&(impl Fn(...) + ?Sized)` parameter when rustc resolves the argument to an existing `&dyn Fn(...)` local. It keeps the generic function for sized closures. The new private function takes that borrowed trait object directly, with no trampoline or extra layer of references. The compiler checks the full signature, including higher-ranked argument lifetimes, before instantiating the body. Rustc sometimes inserts a redundant coercion for this particular argument. The comparison recognizes only an implicit shared reborrow with identical source and destination types, and discards the temporary only if it has no remaining uses. Other trait objects, additional auto traits and mutable callbacks stay outside this rule.

For a [borrowed string key](src/slice_calls/keys.rs), a one-line delegation to a method on a field can use the same check. The source method has an immutable or mutable receiver and a generic shared key reference. The pass emits a crate-visible copy with a concrete `&str` argument, drops bounds already resolved for that key and keeps the original generic entry point. A call in another source file in the same crate can use the copy. The receiver's owner must have no generics. Mutation and lookup have separate identities, even when a client calls both.

The compiler compares the instantiated signature, body, closures and promoted values with the copy. Each caller must make exactly the expected calls. Its Rust MIR must match after reversing the checked substitutions, including argument evaluation, cleanup and return handling. Both library and test configurations participate. Test-only calls, cross-file uses outside the string key case, call names too short for a fixed-width replacement and unsupported bodies stay in the source. The report counts untouched observations when copies are produced. Downstream callers can still encounter the original Rattle limitation.

### Calls to public string key methods

A downstream crate cannot reach a provider's private map. The [provider pass](src/slice_calls/exports.rs) can emit an extra public method inside the original inherent implementation. This adds a hidden entry point for each eligible public delegate, including ones with no local callers. The method takes a shared `&str`. It keeps the receiver, field, return type and operation, including removal through a mutable receiver. It never constructs a temporary key. The generic method remains available for sized callers.

The compiler selects the active field call. Conditional returns must select the same expression in the library and test builds. Each compiler has its own crate identity. The translator checks the signature, lifetimes and instantiated MIR in each configuration and records both identities. The library identity names the hidden method. The generated dependency carries `key_delegates.json`.

The [caller pass](src/slice_calls/imports.rs) checks the direct dependency's content digest, Cargo identity, features and original method. It re-resolves the calls against the generated Rust metadata. For every renamed call the compiler must find the original in the same inherent implementation. It checks the full caller MIR, promotions, call counts, method dispatch and tracked source locations. Unsupported macro arguments, function items, trait calls and re-exports through an indirect dependency can still require a separate translation. A helper is useful only when every relevant caller passes its own checks.

A direct method argument inside a macro needs an extra [expansion check](compiler/binding_expansion.rs). The compiler must find each edited token exactly once as a method name after expansion. In both Rust configurations the complete printed expansion must agree after masking only those names. Passing the same input to `stringify!` or duplicating the call in the expansion fails the check.

```sh
cargo test --locked slice_calls:: -- --include-ignored --test-threads=1
cargo test --locked reach::client::json_tests:: -- --ignored --test-threads=1 --nocapture
```

The [two-library test](src/slice_calls/clients.rs) checks mutation, repeated removal, Unicode, embedded zeroes and an unchanged sized lookup. It also challenges the compiler with a changed identity, a missing call and a different key. The [application test](src/reach/client/json_tests.rs) checks Bald's locked Mach-O text stub parser and dependencies. It rebuilds generated method metadata from the captured Cargo inputs and demands identical package labels before compiling a client. The native JSON and parser comparisons run without proofs.

### Borrowed byte output across crates

A generic destination writer may accept both `&mut Vec<u8>` and `&mut [u8]`. Stock Rattle rejects the latter type argument even when Rust permits it through `?Sized`. The [compiler query](compiler/compression.rs) identifies public root functions with a mutable destination, byte source, optional signed level and a two-argument callback to a local unsafe trait method. The [specializer](src/slice_calls/source.rs) qualifies the trait call to prevent collisions with inherent slice methods. The original generic definition remains available to sized callers.

The [provider pass](src/slice_calls/exports.rs) records an additional hidden public function only after rustc compares the instantiated signature and complete MIR, including the closure body and captures. The [caller pass](src/slice_calls/imports.rs) requires a direct qualified call, an exact dependency and a matching compiler identity. It verifies the call count and compares the caller and promotions after restoring just the callee and its `[u8]` substitution. A call inside a worker is checked in the closure’s own MIR. The [cross-crate controls](src/slice_calls/sinks.rs) exercise both kinds of calls, a collision with `[u8]::fill`, changed arguments, altered captures and incorrect definition identities.

The library configuration and the Rust test configuration each have to pass. For `zstd-safe` the selected test still fails with E0425. The compiler uses the separately recorded `zdict_builder` test graph only for that supplemental check, and only when the single provider is still the original dependency. This does not change the library features or the selected test failure. No native function contract follows from these MIR checks.

## Forwarding a vector's allocation pointer

A direct `Vec::as_mut_ptr` forwarder can resolve to the enclosing trait method in the Rust dialect. Taking the pointer through a slice would give a view of only the initialized elements. The [compiler adapter](compiler/vec_pointer.rs) identifies calls to the standard inherent method on a mutable reference to a global vector, including a second mutable reference. The [source pass](src/vec_pointer.rs) replaces a whole tail call with an equal-width call to a private Rust-dialect function. It temporarily takes the vector, moves its allocation out with `into_parts`, restores the identical pointer, length and capacity with `from_parts`, and returns the pointer. It never borrows the elements, copies payloads or grows the allocation.

The rewrite requires a single direct input, the same local binding and element type in both compiler modes, and compiler confirmation of all four helper calls. Name collisions, calls in macro inputs and conflicting test configurations stop generation. Unrelated methods and compound expressions stay untouched. The [client](src/vec_pointer/tests.rs) writes through successive pointers into spare capacity and checks initial and retained addresses, zero-sized elements, lengths, capacities and payload drops. Original Rust, staged Rust and a stock Rattle binary with fallback disabled agreed. The strict library build still needs a proof transferring the allocation's element model from `into_parts` to `from_parts`. The runtime test is explicitly unproved.

## Private mutable vector bounds

Rattle's standard library lacks the identity implementation of `AsMut<Vec<T>>` for `Vec<T>`. The [compiler adapter](compiler/vec_mut.rs) finds private bounds with a concrete use on a standard vector or a mutable borrow of one. The [source pass](src/vec_mut.rs) qualifies the bound with a local trait that implements just the identity and mutable-reference forwarding. Method bodies, owned storage and exported bounds stay in place. A private conversion requiring a different implementation blocks the rewrite. A public generic API on its own is left for Rattle to check.

The pass checks the owning definition and parameter position, resolved call targets and result types, concrete arguments, lint results and tracked caller locations in the library and test configurations. Rust type hashes erase regions. Rust still type checks the lifetimes in both compilations. A trait declared by the source, an alias for the vector type or an indirect bound cannot be treated as one of these direct conversions.

### Reproducing the Zstd checks

The published `ruzstd` crate omits files its tests read. Use an isolated copy of an already populated local Cargo registry. The [input helper](audit/ruzstd_inputs.py) checks the source against the upstream revision recorded by Cargo, validates all three fixture trees and keeps the original registry intact. The translator has no package-specific download or assumption. Missing required test inputs block generation.

The following commands assume the pinned toolchain and workspace dependencies are present. They require `zstd` and GNU `objcopy` on the path. The temporary directory needs space for a registry copy, the upstream corpus and test builds. Keep it until the audits finish as the recorded source paths refer to it.

```sh
work=$(mktemp -d)
rev=1c7aafb8e668f9ea2f44e6155bb7429e2442a3c1
curl -fLSs --max-filesize 50000000 \
    "https://codeload.github.com/KillingSpark/zstd-rs/tar.gz/$rev" -o "$work/source.tar.gz"
python3 -B audit/ruzstd_inputs.py "$work/source.tar.gz" "$work/cargo"
export CARGO_HOME="$work/cargo"
pkg=$(python3 -B -c 'import sys; sys.path.insert(0,"audit"); import ruzstd_inputs; print(ruzstd_inputs.checked())')
cargo fetch --locked --manifest-path "$pkg/Cargo.toml" --target x86_64-unknown-linux-gnu
export CARGO_NET_OFFLINE=true
./run probe ruzstd@0.8.3 --release
probe=$(readlink -f target/selection)
python3 -B audit/ruzstd_release.py "$probe"
python3 -B audit/ruzstd_cargo.py "$probe"
python3 -B audit/ruzstd_bench.py "$probe"
```

The [comparison](audit/ruzstd_release.py) uses Bald's two selected release units, including `twox-hash` 2.1.4. The [separate test run](audit/ruzstd_cargo.py) uses the upstream test lock with `twox-hash` 2.1.2. It checks the full list of outcomes, including an upstream release-mode panic expectation. The [timing run](audit/ruzstd_bench.py) reads standard library DWARF from the pinned compiler. See the [results and proof failures](../../../clanker-docs/rattle-integration.md#zstd-frames-and-test-inputs) for the scope of each control.

### Preallocated Zstd history

Use the same release probe and Cargo registry as above.

```sh
python3 -B audit/ruzstd_history.py "$probe"
```

The [history experiment](audit/ruzstd_history.py) compares the original `ruzstd` and its generated Rust and Rattle versions with a [byte model](audit/ruzstd_history_cases.py). The three raw clients keep the selected layout, pointer operations and cycle of calls between `repeat` and `repeat_from_dict`. Their private copies add only [accessors](audit/ruzstd_history/raw.rs) to initialize and read every byte of a fixed allocation and a [driver](audit/ruzstd_history/exercise.rs) inside the decoder. The full raw Rattle dependency still has open proof obligations.

A fourth client uses a [projection](audit/ruzstd_history_source.py) of the same generated source. It expresses pointer offsets as indices into one initialized vector and keeps the selected SSE2 target's 16-byte copies, including writes past the requested length when there is space in both spans. [Twelve total functions](audit/ruzstd_history/Contracts.rt.in) cover the no-growth path with a spare sentinel, positive match distance and a counter that can accommodate the match. The [specification](audit/ruzstd_history/specs/Lib.antt) states exactly when a match succeeds, the dictionary and live byte recurrence including overlap, unchanged state and exact fields on errors, and the original counter update. A match wholly inside the dictionary leaves that counter alone. The [proof](audit/ruzstd_history/proofs/Lib.antt) covers disjoint physical transfers and the logical bytes after each match. Allocation, uninitialized space, pointer validity, growth and the rest of the decoder remain outside this theorem.

The runner requires nine wrong changes to fail verification and restores identical executable and verdict bytes. It compares all four clients twice on short, wrapped, overlapping and 256 KiB matches, including chains across the dictionary window. It checks spare bytes, both error fields and their displayed messages as well as live output and counters.

## Non-null slice pointers

The [compiler pass](compiler/slice_ptr.rs) resolves uses of `NonNull<[T]>`, including renamed imports. It checks supported constructors, projections and element types before and after [rewriting](src/slice_ptr.rs). Direct data projections require an immediate cast to a thin pointer. Indirect function values, exposed wide pointers, detected transmutations and foreign signatures involving the representation stop the rewrite. This is a restricted translation. Unsafe code inspecting bytes through arbitrary aliases still needs review.

Rust metadata uses the [type alias](src/slice_ptr/alias.rs) to retain the original type in downstream checks. The [Rattle library](src/slice_ptr/lib.rt) stores a non-null pointer and the count. The [access contracts](src/slice_ptr/access.rt) require validity and the appropriate shared or exclusive permissions. Source, specifications, proofs, the corresponding license and the alias digest travel with the evidence.

```sh
python3 -B audit/slice_pointer.py
```

The [audit](audit/slice_pointer.py) checks a caller verdict, two deliberately invalid contracts, array and empty-slice behavior, the production arena growth and shrinkage methods, overflow rejection and generated instructions. It also times the original Rust, translated Rust with the two-word helper and translated Rattle. The wider arena exercise currently requires a separate unproved runtime target. See [the results](../../../clanker-docs/rattle-integration.md#arena-slice-pointers).

## Joining byte buffers

The [byte join pass](src/join.rs) recognizes the standard slice `join` with one `&u8` separator and a result of `Vec<u8, Global>`. It accepts byte slices, standard byte vectors and `Cow<[u8]>` as elements. The compiler checks the selected method before and after the edit in both library and test builds. Only the method token changes at the call site. A new import brings the [safe implementation](src/join/library.rs) into scope. Size calculation and copying each visit the inputs once. User-defined `Borrow` implementations could change the view between visits and are outside this rule.

```sh
./run probe shlex@2.0.1 --release
python3 -B audit/byte_joins.py "$(readlink -f target/selection)"
```

The audit compares the locked Cargo library with the generated package. It checks successful quoting, rejected NUL bytes and parsing the bytes back into the original words. No strings are sent to a shell. The helper passes strict checking. The UTF-8 conversions in the dependency still lack proofs. Runtime-only results appear separately.

## Boxed arrays and cell views

The [buffer pass](src/buffers.rs) recognizes standard `TryInto` from a Global boxed slice to a box of an array. It keeps the actual array length, returns the original box on failure and replaces only the method name on the source line. A second rule resolves both inherent `Cell` methods that view a mutable slice binding as a shared slice of cells. The [support library](src/buffers/library.rs) supplies both operations to Rust and Rattle from one Rust-dialect source. Existing safe crates can keep forbidding unsafe code. The allocation and layout obligations of the helper remain open.

The compiler checks both configurations again after rewriting. The selected method must resolve to the generated dependency. An edited borrow must retain the original binding. Imported names, indirect calls, conditional differences and edits that would shift source locations can block generation. The published support label and the separate `buffer-probe.json` record its inputs and front-end outcome.

```sh
./run probe miniz_oxide --release
miniz=$(readlink -f target/selection)
./run probe zlib-rs@0.6.9 --release
codec=$(readlink -f target/selection)
python3 -B audit/test_compression.py
python3 -B audit/compression.py "$miniz" "$codec"
python3 -B audit/zlib_stream.py "$codec"
python3 -B audit/zlib_roundtrip.py --gdb gdb "$codec"
python3 -B audit/box_slice.py
```

The [compression comparison](audit/compression.py) checks the locked Cargo release build, the generated sources under rustc and the same generated sources under Rattle. The driver includes Bald’s complete `deflate_piece`, checking the actual returned checksum against Python’s zlib. The [test cases](audit/deflate_cases.py) include exact three-byte matches, invalid history references, output limits, independent pieces around 256 KiB and corrupt streams. The [stream audit](audit/zlib_stream.py) also compares release Adler and CRC, raw DEFLATE, zlib and gzip. It checks all 32 input alignments, output canaries, consumed and produced counts, status, dictionary ID and error strings. All three codec audits accept the successful `reach bald zlib_rs --release` report as the codec argument. The ownership audit inspects the optimized length check and cell view in a separate generated library. The audits record proof failures separately from the unproved runtime comparisons.

The [round-trip audit](audit/zlib_roundtrip.py) compares every encoding and decoding call, including returned cursors, error strings, level changes, dictionary retries and a second member after reset. Python zlib independently validates each complete wire image. The audit preserves the 0.6.9 `InflateFlush::Trees` error on re-entry at certain sync and full flushes, including the earlier output prefix. Bald uses `Finish` here. Optional `--gdb gdb` traces optimized match comparison, hash sliding and the native CRC leaf on a host with AVX2 and PCLMULQDQ. Use `python3 -B audit/test_zlib_roundtrip.py` for malformed transcript controls.

### Private packed checksums

The [compression handoff](../../../clanker-docs/rattle-compression.md) maps the release translation, native calls, focused proofs, differential tests, timing results and remaining downstream blockers to their individual experiments.

On x86-64 GNU/Linux, use the release graph, with the test graph in the Cargo cache. The commands below leave registry and workspace sources intact. The first command assumes Cargo has already fetched the workspace lockfile.

```sh
cargo fetch --locked --manifest-path "${CARGO_HOME:-$HOME/.cargo}"/registry/src/*/zlib-rs-0.6.9/Cargo.toml --target x86_64-unknown-linux-gnu
./run reach bald zlib_rs --release
codec=$(readlink -f target/reach/bald)
./run probe zlib-rs@0.6.9 --release
cargo test --locked compression::
python3 -B audit/zlib_tests.py "$codec"
```

The [codec pass](src/compression.rs) requires resolved packed byte products and carryless multiplication in the same standalone release library. The [rustc inspector](compiler/compression.rs) records const parameters, direct slice reborrows and foreign function pointers. Before publishing, the [array pass](src/compression/arrays.rs) reads private CRC tables computed by rustc from relocation-free object data and checks the generated tables against the same bytes. Rust rechecks the library and its tests, tracked references and allocator signatures. The generated `checksum_control` directory retains this Rust-compilable stage.

The [target pass](src/compression/packed.rs) retains the dispatch, cache, guards, Adler vector loop, comparison loop, inflate and deflate code. Two private sets of register operations use stock Rattle SIMD. The AVX2 and BMI annotations are redundant on the x86-64-v3 executable target. Cargo's selected baseline and features still govern the library. The separate `checksum_host` Rust dependency evaluates the eight standard-library feature queries and runs the original carryless CRC leaf. Four 128-bit words carry its state across the boundary. The pass verifies the caller arguments and the exact prefix of the native fold method. It carries both minimum-length assertions and the copy-length assertion into the translated caller. This preserves Rattle panic diagnostics before the native call, where a Rust panic cannot unwind through the shim. No checksum or decoder is stubbed. This is an experimental mixed-language library. Passing MIR does not certify its unsafe operations, native imports or optimized code.

### Replaying the upstream zlib-rs tests

The [test audit](audit/zlib_tests.py) needs a processor supporting PCLMULQDQ and SSE4.1. It runs both the original crate and `checksum_control` twice under Cargo's upstream test lock, using the same release features as Bald. A [private recording build](audit/zlib_test_source.py) captures the actual QuickCheck 1.0.3 arguments and crc32fast 1.4.2 results for each test separately. These test-only packages do not enter the application graph. The recordings vary between runs.

The stock Rattle harness uses the original QuickCheck macro and property bodies. Its [test adapter](audit/zlib_tests/replay_checks.rs) replays the recorded arguments, and a [CRC transcript reader](audit/zlib_tests/replay_crc.rs) checks the exact seed, bytes, call order and final cursor. The [runner](audit/zlib_replay.py) independently checks every reference result with Python zlib. Rattle's `core::mem::offset_of!` evaluates the five cache-line assertions. The audit also compares 100 generated configurations, valid and invalid [fold calls](audit/zlib_tests/boundaries.rs), the exact short-input and wrong-length panics, and the `incorrect data check` debug output. The debug macro in Rust includes its source location.

The audit checks names and expected panics against all 86 upstream release tests. Each stock harness test runs twice in its own process. The private test dependencies remove the unresolved test macros. Both the library and test configuration still have 14 foreign calls at strict checking, so these comparisons are unproved.

### Exact DEFLATE bit consumption and lookahead

Using the selected zlib-rs release report above, run

```sh
python3 -B audit/test_inflate_bits.py
python3 -B audit/inflate_bits.py "$codec"
```

The [reader audit](audit/inflate_bits.py) first checks the full library proof diagnostics. It takes the same digest-checked `inflate/bitreader.rs` from the original Rust, Rust control and generated Rattle packages and appends fixture accessors only to private copies. A separate [indexed projection](audit/inflate_bits_source.py) carries the source slice along with two offsets, reads eight bytes through `u64::from_le_bytes` and copies to an exclusive slice in the body of `Read`. It omits the raw pointer getters. Neither pointer provenance nor equivalence of address arithmetic follows from the indexed proof.

The [contracts](audit/inflate_bits/Contracts.rt.in) cover 19 reader operations and three [compositions](audit/inflate_bits/compare.rs). The [proofs](audit/inflate_bits/proofs/Lib.antt) account for speculative bits above the reported count and prove that OR-ing the repeated bytes into the register is sound. With a clean sub-byte buffer, requests through 56 bits have the same value, position and residual bits on the slow and fast paths when the latter has eight available bytes. Short reads retain all bytes pulled and distinguish `Err(ReturnCode::Ok)` from success. The individual `need_bits` contract extends to 64-bit requests and specifies the actual truncated shifts. Sync search covers initial counts below 40, which is the limit imposed by its four-byte output.

A [stream specification](audit/inflate_bits/specs/Lib.antt) indexes a single unbounded little-endian integer by the sum of the requested widths. The loop starts with the fast inflater’s 15-byte guard and uses the pre-refill word when it holds enough bits. The result covers every output code, the exact maximal prefix processed under that guard, untouched output, unused whole bytes returned and the remaining low bits. The widths are inputs. This theorem does not verify Huffman lookup, match decoding or the full inflate state machine. Inspecting the strict x86-64-v3 executable checks the full-word BMI2 shift. The [Python model](audit/inflate_bits_cases.py) compares every step in both Rust builds, the unproved raw translation and the strict executable twice. The audit rejects eleven private mutations and requires the original verdict and bytes after restoration.

### Huffman table allocation

```sh
python3 -B audit/test_inflate_tables.py
python3 -B audit/inflate_tables.py "$codec"
```

The [table experiment](audit/inflate_tables.py) checks the release builder against an independent [canonical prefix expansion](audit/inflate_table_cases.py). It reads all slots and sorted symbols, including unused entries and partial writes on capacity errors. Inputs include both exact DEFLATE table limits, every complete length histogram for up to 19 metadata symbols of at most seven bits, generated data blocks, oversubscribed and incomplete trees, empty trees and fixed arrays. Four reserved fixed entries have a different operation from the generated table. The checks retain the original normalization.

Both Rust controls and unproved Rattle call the actual release unit. The [strict builder](audit/inflate_builder_source.py) retains the selected algorithm, constants, fixed arrays, Code declaration and upstream tests. Its private source spells two `Ord` calls with `usize` to expose the concrete contracts. The driver checks that rustc emits identical MIR and objects for both spellings.

The [builder proof](audit/inflate_builder/inflate_tables/proofs/Lib.antt) follows the real loops, including the reversed u32 counter, subtables, strided replication and partial writes on allocation failures. [BuildInput and Built](audit/inflate_builder/inflate_tables/specs/Lib.antt) state the limits and outcomes. Successful tables satisfy the [same lookup predicates](audit/inflate_payload/Spec.antt.in) used for fast and slow decoding. The comparison includes every metadata histogram with all eight requested root widths from zero through seven.

A separate [total checker](audit/inflate_budget/lib.rt) counts widths and computes the [space formula](audit/inflate_budget/specs/Lib.antt) or rejects a malformed histogram. It handles the two dynamic decoder widths of ten and nine bits. A single one-bit symbol is legal here. The metadata alphabet requires the extra rejection in the driver.

At the root each unresolved prefix needs two child entries. At each later level the remaining slots form a suffix in canonical order. Round the suffix length up to the size of a whole prefix group when doubling unresolved subtables. The [proof](audit/inflate_budget/proofs/Lib.antt) bounds the sum of these costs at 308 and 80 entries beyond the respective roots, for at most 286 and 30 active symbols and lengths through 15. The strict harness checks the prediction against the returned allocation and status. Agreement with this independent estimator and byte equality between the checked and release builders are runtime comparisons.

### Dynamic DEFLATE headers

```sh
python3 -B audit/test_inflate_headers.py
python3 -B audit/inflate_headers.py "$codec" --gdb gdb
```

The [header projection](audit/inflate_header_source.py) takes Table, LenLens and CodeLens from the same dispatcher. The indexed reader exposes exactly which bits a call takes, including the bits left when repeat 16 occurs before any previous length. The [contracts](audit/inflate_headers/Consume.rt.in) cover every code, the repeat bounds, the entire written range, unchanged surrounding lengths, and exact NUL-terminated failures. The metadata parser proves the permutation and zero padding. A [lookup](audit/inflate_headers/Lookup.rt.in) either uses the held bits, takes a single byte, or stalls without dropping a bit. The [loop](audit/inflate_headers/Loop.rt.in) proves termination, the cost in bits, preservation of the logical unread suffix, the 15-bit length bound and the end-of-block check. It requires a bounded metadata table. The checked client tests that precondition on the output of the unchanged builder, whose own default contract gives partial correctness.

The [fixtures](audit/inflate_header_members.py) cover every legal run, repeats spanning the two alphabets, root widths one to seven, malformed trees and two headers reaching both allocation bounds at once. Each byte cut gets a Trees request. Suspensions get an empty retry and a resumption. Both Rust builds and unproved Rattle run through actual Inflate, including the payload, checksum and next-member boundary. The indexed client runs the same header cuts through table construction. The [oracle](audit/inflate_header_cases.py) compares pending bits, table identifiers and widths, every length, the sorting workspace and the full successful tables. GDB checks fast-loop entry after each maximum-sized header and its absence after each malformed header. Pointer validity, the mapping to the original dispatcher and the remaining payload path are runtime comparisons.

### DEFLATE match copies and window padding

Run `python3 -B audit/test_inflate_writer.py` and `python3 -B audit/inflate_writer.py "$codec"` in the same x86-64-v3 setup. The [writer experiment](audit/inflate_writer.py) exercises the runtime dispatch, the AVX2 specialization, the 8-, 16- and 32-byte helpers and the exact-copy `inflateBack` variants. The raw controls initialize all spare bytes, pad the independent window and put canaries around the output. Both Rust versions, raw Rattle and strict Rattle report the entire destination along with per-operation lengths and fullness. Fixtures include every destination alignment, overlapping and distance-one matches, zero lengths, exact-capacity thresholds, mixed sequences and 256 KiB outputs with a 32 KiB history.

The [indexed projection](audit/inflate_writer_source.py) uses initialized bytes instead of MaybeUninit, a vector for the output and separate same-storage and external-window versions of the chunk primitive. It loads each full array before storing it. The [contracts](audit/inflate_writer/Contracts.rt.in) assume a valid positive distance, room for the logical bytes and 64 bytes of window padding on the wide path. They prove the logical matches are repetitions of the original period and specify the physical writes, including spare bytes. At exactly one vector of extra space the window path can round up while an in-buffer match cannot. A short in-buffer source can include the original destination bytes during the first load. Later loads can instead see bytes written by earlier chunks. The [model](audit/inflate_writer_cases.py) checks both cases. The proof leaves raw pointer validity, uninitialized storage and feature detection outside its scope.

### Fast and slow Inflate matches

```sh
python3 -B audit/test_inflate_match.py
python3 -B audit/inflate_match.py "$codec" --gdb gdb
```

The [match audit](audit/inflate_match.py) extracts the fast copy branch in `inflate_fast_help_impl` and the `Mode::Match` loop in `dispatch` from the selected 0.6.9 release. It checks the second slow copy in `len_and_friends`. The [projection](audit/inflate_match_source.py) takes decoded length, distance, window state and initialized storage. It specializes to ordinary SANE operation with strict distance-to-header checking off, as in the original, and uses the checked Writer helpers at the chosen width. In the paired driver this is 32 bytes. The proof starts after Huffman decoding and ends at a return to the decoder. `Short(n)` leaves `n` match bytes, and `TooFar` represents entry to the bad-distance state. The [recurrence](audit/inflate_match/specs/Lib.antt) indexes history modulo the window until references reach the output itself. The two branches produce the same prefix even when the room and speculative spare bytes differ. An empty output takes priority over a bad distance in the slow branch.

The [stream client](audit/inflate_match/stream.rs) drives the ordinary release API with stored history, a single fixed-code match, a zlib trailer and extra input. [Cases](audit/inflate_match_cases.py) cover every length, both ends of all distance ranges, wraparound, transitions into overlapping output, retries and wrong checksums. It checks each step against the oracle and compares both Rust traces and the unproved translation, including canaries, spare bytes and exact cursor positions. GDB additionally checks entry to the actual AVX2 routine above and below the output threshold. The strict executable covers the indexed branches and their composition. Raw pointer operations, the full stream state machine, checksum dispatch and the source projection still require separate evidence.

### DEFLATE payload dispatch and suspended symbols

Use the selected zlib-rs reach or probe directory.

```shell
python3 -B audit/test_inflate_payload.py
python3 -B audit/test_inflate_continue.py
python3 -B audit/test_inflate_resume.py
python3 -B audit/test_inflate_stream.py
python3 -B audit/inflate_payload.py "$codec" --gdb gdb
python3 -B audit/inflate_continue.py "$codec" --gdb gdb
python3 -B audit/inflate_resume.py "$codec" --gdb gdb
python3 -B audit/inflate_stream.py "$codec" --gdb gdb
python3 -B audit/inflate_rates.py "$codec" --gdb gdb
```

The [payload audit](audit/inflate_payload.py) compares the actual fast helper and the zero-room slow reader against a bit-at-a-time model. It checks the order of the optimized word loads. The [dispatch audit](audit/inflate_continue.py) instead calls the original `len_and_friends` on both sides of its 15-byte input and 260-byte output thresholds. It compares the entire destination, decoder status, error text, byte cursor, held bits and fields that survive across symbols. GDB checks dispatch and the checked reader's call order. The [separate benchmark](audit/inflate_rates.py) runs Bald's actual `fast_zlib_member`, including Adler validation and failed decodes.

The [checked walk](audit/inflate_continue/Continue.rt) starts in Len with clear pending fields and fewer than eight clean buffered bits. It requires validated two-level tables and a valid indexed history. Its [trace](audit/inflate_continue/Spec.antt.in) joins the fast loop to consecutive slow symbols, exact partial match copies and failures. It covers one dispatch. The raw release code, native calls and equivalence to pointer-based reads remain outside that proof.

The [restart audit](audit/inflate_resume.py) uses the actual `State::dispatch` with block flush. Its [checked step](audit/inflate_resume/Resume.rt) resumes at each incomplete operand, a literal, a match or Len. The [client](audit/inflate_resume_source.py) carries prior status, rebinds the input and supplies the indexed history for each call. The [table proof](audit/inflate_connect/Proof.antt.in) establishes the reader's precondition for dynamic tables built successfully by `inflate_table`. The fixed tables and the validity of a resumed state are checked at entry. The per-call theorem covers the indexed step. Equivalence over a whole session is tested.

The [live-window audit](audit/inflate_stream.py) keeps the original window, checksum and pending decoder operation across changes of input and output slices. The [checked call](audit/inflate_stream/Roll.rt) composes dispatch, circular history updates and the packed Adler calculation on the full initialized prefix of the current writer. The driver compares the physical window including padding and the running checksum after every call, including data errors. It starts inside a block with the tables selected. Header and trailer handling in the outer API are tested separately.

### Inflate history and suspended matches

Run the [window and retry audit](audit/inflate_window.py) with the release report used above.

```shell
python3 -B audit/inflate_window.py "$codec"
```

The indexed window keeps a circular history, spare bytes and the original reverse distances. Stock Rattle proves the physical contents, cursor, length and checksum after each extension. The proof uses the checked AVX2 Adler implementation and includes bytes that a long write discards from history. A second client reuses the slow and fast match proofs. Starting at a valid decoded match, it compares uninterrupted output with a paused copy, a window update and a retry in a fresh destination. A distance beyond the retained window can work on the original destination and fail on retry. The contract includes this failure and the checksum of the prefix. The proofs assume enough room on retry and exclude the surrounding Inflate state machine.

The audit checks 16 rejected mutations, then compares the restored executables with original Rust, the Rust intermediate and the translated release code. It checks repeated wraps, full replacements, clears, spare bytes and the digest after every step. The gzip comparison also requires the native CRC helpers. The [resumption cases](audit/inflate_resume_cases.py) exercise actual DEFLATE streams with all remaining lengths from 1 through 258 and corrupt trailers.

### Inflater checksum and trailer retries

```sh
python3 -B audit/test_deflate_wire.py
python3 -B audit/test_inflate_trailer.py
python3 -B audit/inflate_trailer.py "$codec" --gdb gdb
```

The [trailer audit](audit/inflate_trailer.py) extracts the active zlib branches of Check, Length, the error setter and the inflate epilogue. The [projection](audit/inflate_trailer_source.py) starts with a byte-aligned clean accumulator holding up to four bytes, an initialized history window, validation enabled, and a writer containing the output of the last DEFLATE step. An empty history is valid when its window has positive capacity. The existing checked BitReader, Writer, Window and assembled Adler kernels supply the primitives. The [return contract](audit/inflate_trailer/Stream.rt.in) covers the two stages of output accounting, consuming input through the checksum, wrapping totals, history, data type, message, status and the potentially different public and internal Adler values. The [two-call composition](audit/inflate_trailer/Call.rt) proves the big-endian decision or continued suspension for every cut before byte four. It covers arbitrary valid initial histories, earlier checksums and trailing bytes. The second call offers no output space. The harness is a partial file reader that checks these preconditions.

The [wire client](audit/inflate_trailer/client.rs) runs both Rust controls and unproved release Rattle from the beginning of each member. Only private copies get read-only state observers. It compares full buffers, including overwritten spare bytes, every live history byte, pending bits and repeated errors. The [fixture parser](audit/deflate_wire.py) walks RFC 1951 blocks and models wide stores to derive the starting image for the strict client. The [cases](audit/inflate_trailer_cases.py) exercise truncation, appended members, every single-bit checksum and length error, wraparound, empty reads and output through 256 KiB. With GDB the audit checks actual nonempty AVX2 calls, starting sums, lengths and the checked assembly's stripe counts. Gzip, native CRC, pointer validity, the path into Check, and post-terminal calls are runtime comparisons. The strict proof is limited to the indexed zlib transitions.

### Checked DEFLATE pieces and ordered checksum collection

The [miniz audit](audit/miniz_strict.py) uses the resolved miniz probe and zlib reach above. It also needs the x86-64-v3 Adler proof inputs. The optional debugger trace checks exact packed stripe counts, distances, copy lengths and branch selection.

```shell
python3 -B audit/test_miniz_strict.py
python3 -B audit/miniz_strict.py "$miniz" "$codec" --gdb gdb
```

The [projection](audit/miniz_source.py) retains the three zeroed heap buffers and checks each fixed extent on borrow. It gives two test closures explicit unit results. Stock Rattle checks the library, its upstream test harness and a client of Bald’s `deflate_piece`. The [contracts](audit/miniz_strict/specs/Lib.antt) cover ordered reads from a three-byte match, the overlapping and direct copy paths, and the bytes outside each destination. For `transfer` and `apply_match` the proofs assume a valid backreference, room for the entire match, the DEFLATE length limit and a nonwrapping output buffer.

Each successful piece returns the checksum of its entire destination. The [collector](audit/miniz_strict/Collected.rt.in) applies the loop to output chunks in order and uses the checked Adler implementation and trailer decision. This partial correctness proof starts with a proposed partition. The marker search, correspondence of the projection to Cargo and scheduling are separate runtime checks. Ten deliberate changes to the copies, checksum and acceptance conditions must fail the intended obligations.

The [runtime cases](audit/miniz_cases.py) compare original Cargo, the Rust intermediate, projected Rust, the unproved release translation and the checked executable twice. They reconstruct block-boundary states, retry with unused bits and remaining input, compare the entire output and canaries, and permute distinct pieces. The upstream test names and results must also match across both Rust builds and the checked Rattle harness.

### Parallel compression, decompression and compressed sections

The [focused client](audit/shards.py) needs GNU/Linux x86-64, four available CPUs, system `libzstd.so.1` for an independent oracle, the release Cargo caches and the ruzstd corpus described below. Resolve each report before the next run changes a selection link.

```sh
./run reach bald zlib_rs --release
codec=$(readlink -f target/reach/bald)
./run probe miniz_oxide --release
miniz=$(readlink -f target/selection)
./run probe memchr@2.8.3 --release
memchr=$(readlink -f target/selection)
./run probe libdeflater@1.27.1 --release
deflate=$(readlink -f target/selection)
./run probe zstd-safe@8.0.0 --release
zstd=$(readlink -f target/selection)
./run probe ruzstd@0.8.3 --release
ruzstd=$(readlink -f target/selection)
./run generate bald-binary-read --release
records=$(readlink -f target/selection)
./run probe rustc-hash@2.1.3 --release
table=$(readlink -f target/selection)
python3 -B audit/test_section_cases.py
python3 -B audit/test_shards.py
python3 -B audit/shards.py --bench --gdb gdb "$codec" "$miniz" "$memchr" "$deflate" "$zstd" "$ruzstd" "$records" "$table"
```

The two focused shard clients bind the one slice call to the concrete `zstd-safe` entry in the selected package’s `byte_sinks.json`. Their original and focused Rust controls pass the slice directly. The separate vector call stays generic. Because these are projected clients, the harness checks the exact original call site and generated function hashes. The automatic import and its caller MIR checks run separately in the translator.

```sh
python3 -B audit/test_zstd_sinks.py
python3 -B audit/zstd_sinks.py "$zstd"
python3 -B audit/zstd_tests.py "$zstd"
python3 -B audit/bald_compression.py "$deflate" "$zstd"
```

The [slice audit](audit/zstd_sinks.py) links the captured Cargo archive in all three programs. Original Rust, generated Rust and unproved Rattle return the raw success length or error value and every guarded destination byte twice. It exercises short buffers, negative and positive compression levels, checksum bits, truncated and concatenated frames, skippable records and exact 256 KiB boundaries. System libzstd generates checksummed inputs and independently decodes each successful encoding. The native codec and the focused call edit are outside a Rattle proof.

The [release check](audit/shard_release.py) walks the application’s Cargo target graph, checks the Rust reference artifacts and verifies the extracted functions. Original `bald-debug-compress` produces inputs on one and four threads. The reference compares private functions with public decompression and section APIs where available. A second Rust process uses the focused adapter. The unproved Rattle process executes Bald’s splitting, worker closures, decoders, ordered checksum combination, trailer checks, fallbacks, header parsing and ELF32 endian selection. The [native host](audit/shards/host.rs) runs the real Bald Rayon pool, including indexed iteration and short-circuiting. The focused adapter transports slice offsets and typed diagnostics. Its sealed integer macro resolves the three slice-to-array conversions on each concrete type. This avoids a lifetime mismatch in the stock prover at both 128 and 512 levels of type nesting. The generated record and endian module gets a separate library theorem check. The two integer byte orders inherit their default accessors, which are marked final only in this projection. The projected storage owner and diagnostics cover this client only. The complete storage and error packages remain separate dependencies. The host, the CPU providers, the zlib-rs PCLMUL leaf, libdeflate and native Zstd stay native. No foreign axioms are supplied.

The [encoder cases](audit/shard_encoding.py) compare Bald’s actual `zlib` and `zstd` outputs, including level zero’s stored blocks, levels 1 through 9, empty inputs, shard boundaries and the 128 KiB switch between ruzstd and native Zstd. Each worker keeps the encoded bytes in a unique guest-owned slot until Rayon joins. Neither a vector nor its allocator crosses the boundary. Python zlib checks the whole member, Adler trailer and independent raw pieces. System libzstd checks each frame. The original Cargo encoder and the Rust adapter run with the same release features as the translated client.

The [decoder cases](audit/shard_cases.py) cover the 4 MiB threshold, the last partial 256 KiB piece, false sync markers, cross-piece history, size limits, concatenation, truncation, native window limits, compressed sections and legacy headers. The client compares exact return values, messages, diagnostic categories and bytes twice. The scheduling checks allow nondeterministic cancellation but require real overlap. A flipped zlib Adler trailer fails. Bald’s existing fallback to ruzstd accepts a flipped Zstd content checksum after native rejection. The audit requires both outcomes and checks the corrupted frame independently.

The [section tests](audit/section_cases.py) exercise the source of [`parse_for_link`](../../../crates/bald-input-decompress/src/sections.rs), including large section groups, inner decoder jobs, the two stream policies, eager and deferred failures, and the high-ratio policy for overlapping layout. The Cargo control uses `LinkStorage`. The focused side keeps the two storage settings in the request and holds decoded sections in shared owned vectors. The initialized entries use the original `Once` methods. Concurrent reads of cloned views must return the same buffer or the same cached error. Tests check all diagnostic causes in order, the deferred list, exact group ranges, visited indices, retained entries, initializations and inner chunk lengths. The native pool runs the original grouping and joining operations and the blocking-section guard. The guest owns the closures and the initialized map.

`--gdb PROGRAM` optionally traces specific symbols outside the timings. `--bench` optionally measures median throughput, CPU time and peak RSS with untimed warmups, six interleaved trials and affinity restricted to one, two or four CPUs. Each measured process opens a pool, decodes the same input eight times or encodes it four times, joins its threads and writes one output. The parent checks the output of each process. The two-member BFD workload uses the extracted Rust member loop. The other Cargo measurements call the public Rust `inflate_in`, `zlib` or `zstd` directly.

### Widening compressed ELF32 input

The [image audit](audit/elf32_cases.py) also needs Clang with x86, ARM and PowerPC targets, LLVM objcopy and GNU objcopy. Keep the shell variables above. Save the codec report **before** starting this larger reach. The full closure currently has independent failures. Use the completed report directory printed at the start of that command. The [dependency check](audit/elf32_source.py) requires a validated release capture and successful MIR for the exact record libraries and their target dependencies.

```sh
./run reach bald bald-input-decompress bald-input-elf32 bald-debug-compress --release
python3 -B audit/test_elf32.py
python3 -B audit/shards.py --elf32 FULL_REACH_DIR --gdb gdb "$codec" "$miniz" "$memchr" "$deflate" "$zstd" "$ruzstd" "$records" "$table"
```

The Cargo reference calls `transcode` and `transcode_summary` with the real storage owner. The focused client keeps the widening, byte swapping, summary selection, alias detection, REL and RELA planning and target inflation logic. Generated packed record constructors store the same integer fields. The driver returns the copied image in a vector, or passes its table directly to `parse_for_link`. It excludes non-summary relocatable objects of at least 256 KiB that could require a Linux mapping, and requires the actual placement plan to request no splice. Large executable images still run parallel byte swaps, section groups, decoder jobs and relocation decoding across shard boundaries.

[Fixtures](audit/elf32_files.py) include compiler-generated little- and big-endian debug records, both modern encodings, GNU legacy sections and native x86-64 ELF64 controls. Check the original and widened bytes, actual addends including SH-4 and Thumb instructions, diagnostics, summary disposition, both policies on concatenated members, cache reads and word chunk lengths. The complete image and each diagnostic are compared even when an independent oracle checks only selected fields. An unproved callback executable remains separate from the record reader theorem.

### Compression on the translated worker pool

[Run the same workload](audit/shard_pool.py) using one completed release reach for all 36 translated dependencies. Use the three-root command above. A failed overall reach is expected until the remaining parents translate. The runner requires successful MIR checks for the exact closure used here. Use the immutable directory printed by the command, including when the reach exits nonzero.

```sh
python3 -B audit/test_shard_pool.py
python3 -B audit/shard_pool.py FULL_REACH_DIR --gdb gdb --bench
```

The [release checks](audit/shard_pool_release.py) follow the target dependencies of the three roots, verify source and feature identity against the reference build, verify generated Bazel edges, check the native codec inventories and reuse the queue audit. Both native codec features remain enabled on the Rust and Rattle clients. The [projection](audit/shard_pool_source.py) keeps the original Rayon iterator chains, `Par::install`, worker creation and joins, `Once`, error chains, packed records and the generated relocation and byte-order dependencies. Use the same ownership boundary for sections and copied images as above. All three programs return the entire output and the exact diagnostic. The original Cargo reference uses the public APIs and the link storage owner. The second Rust control checks the focused ownership changes and keeps the original slice destination. The unproved Rattle binary has no Rust scheduler callback library.

The [optional execution trace](audit/shard_activity.py) matches function entry and return on each GDB thread against the translated worker loop. Require 17 balanced jobs with actual overlap on four workers for both encoders and decoders, and zero decoder jobs in the one-worker control. Traces are separate from the checked, interleaved process measurements. The volatile pair transfers, native Zstd and libdeflate, CPU queries, CRC leaf and allocator dependencies remain outside the verification result. The runner requires the specific zlib-rs and volatile theorem refusals before using the unproved build. The experiment leaves the whole-program verdict and race freedom open. To attempt the entire client library theorem separately, run `python3 -B audit/shard_pool.py FULL_REACH_DIR --check-library`. This forwards Bazel’s exit status and all diagnostics. The Rayon contracts action can exhaust a 16 GiB machine.

### From the first zlib marker to the whole checksum

```sh
python3 -B audit/test_zlib_split.py
python3 -B audit/zlib_split.py "$miniz" "$codec" FULL_REACH_DIR --gdb gdb
```

The [split audit](audit/zlib_split.py) requires the same translated miniz, adler2 and zlib-rs libraries in the three reports. The pool clients keep the actual `sharded_zlib` and add a [separate query](audit/zlib_split_source.py) for every offset returned by its bounded `memchr::memmem::Finder` search up to the first miss. Check these against an independent search. Compare the direct decision, LLD and BFD fallbacks, typed errors and output bytes twice. [Valid limit cases](audit/zlib_split_cases.py) vary the encoded length of a 256 KiB piece with stored and empty fixed blocks so that a marker straddles the 512 KiB limit by one, two or three bytes. Also vary the final tail, 8× ratio, worker count, checksums, history, concatenation and misleading markers in the stored payload.

The [strict client](audit/zlib_split/client.rs) takes the observed offsets as untrusted evidence. It rechecks every required hit with a [total first-occurrence proof](audit/zlib_split/zparts/proofs/Lib.antt). With the worker count explicit, the original size, wrapper, partition and tail tests accept exactly the [specified layouts](audit/zlib_split/zparts/specs/Lib.antt). A successful layout is unique, covers the entire raw stream in order and respects the piece bounds. The marker rule alone permits an empty tail. The [whole-member proof](audit/zlib_split/member/lib.rt) also applies the checked piece decoder and ordered Adler fold above. Any returned bytes have the advertised length and checksum. This last result is partial. The equivalence of the captured search to the optimized implementation, successful DEFLATE decoding and Rayon scheduling remain runtime comparisons. Sixteen mutations must fail the intended proof obligations. With GDB, check the optimized search, worker, combine and checksum entries as well as each checked piece length, final flag and packed stripe count on good and bad trailers.

### Big-endian compressed ELF64

```sh
python3 -B audit/test_be64.py
python3 -B audit/shard_pool.py FULL_REACH_DIR --be64 --gdb gdb
```

This option adds [big-endian ELF64 inputs](audit/be64_cases.py) and can run together with `--validator` and `--bench`. Use Clang and llvm-objcopy with SystemZ, SPARC V9, AArch64, zlib and Zstd support. Compare complete images against [an independent field reader and writer](audit/be64_files.py) and the original Cargo `transcode`, `summary` and `InPlace::apply_for`. Rejected in-place requests must leave every byte alone. The [focused translation](audit/be64_source.py) checks the sources of the planner, slice prefix, splice threshold and partial image policy. It retains the converted header table, alias checks, amplification retry and all section swaps. Owned output vectors stand in for the arena. Full relocatable copies require small files or a program header to exclude page splicing. The client excludes PPC64 relocatable files that can require `.opd` growth.

Feed the resulting sections through the same eager and deferred reads as ELF32. Check SysV and GNU tables flagged compressed, short compression headers, reserved words, legacy sections, extended numbering, library property notes and selection of retained payloads. GDB separately counts a single conversion of aliased bytes on both the copy and in-place paths. It checks worker overlap across the 1 MiB section table threshold and on 17 independent decoder jobs, and the ruzstd fallback after native rejection of a corrupt Zstd checksum. The same proof limits as the worker client apply.

### Independent compressed DWARF validation

[This checker](audit/dwarf.py) uses the validator’s own release graph. Its `miniz_oxide` lacks the linker’s `block-boundary` feature, `adler2` has no features, and `twox_hash` has only `xxhash64`. The full probe currently reports unrelated dependency failures. Use its completed output directory. The [release check](audit/dwarf_release.py) needs a fresh identical Cargo unit graph, successful MIR for each codec and a matching feature and source hash for every target rlib. Retain the upstream ruzstd data and install the `zstd` CLI for independent checksummed inputs.

```sh
./run probe bald-validate-compression --release
python3 -B audit/test_dwarf.py
python3 -B audit/dwarf.py VALIDATOR_PROBE_DIR
python3 -B audit/shard_pool.py FULL_REACH_DIR --validator VALIDATOR_PROBE_DIR --gdb gdb
python3 -B audit/shards.py --validator VALIDATOR_PROBE_DIR --elf32 FULL_REACH_DIR --gdb gdb "$codec" "$miniz" "$memchr" "$deflate" "$zstd" "$ruzstd" "$records" "$table"
```

Either of the last two commands runs both consumers of the same compressed ELF64 payloads. The standalone validator command can be omitted in that case. The [focused source](audit/dwarf_source.py) keeps `codec.rs`, `prepare`, `replaced` and `Pending::resolve`. The test supplies ELF records and the normalized compression options. The reference uses the public Rust `inventory_with`, `expand` and `prepare` and extracts the private `decode` and `shrinks` code unchanged. The focused control and Rattle use two command fields, the actual record declarations and the same DWARF logic. File parsing and later runtime-address checking are separate tasks.

The [samples](audit/dwarf_cases.py) check invalid content checksums, concatenated members, trailing bytes, size limits, exact buffers after failure, incomplete two-phase metadata changes, requested compression, padding, merged strings and relocations. All 101 upstream Zstd frames are checked along with altered and concatenated copies. Empty frames can succeed at a lower API and fail the validator’s progress check. A flipped Zstd checksum accepted by the input reader must fail validation. The validator client produces a library theorem. Failures in its dependencies still prevent an executable verdict. The runtime comparisons use separate unproved targets with fallback disabled.

### Strict Zstd content checksum

Use the same validator report and upstream data. The [checksum experiment](audit/content_sum.py) also needs GNU objdump and system `libxxhash.so.0` as an independent oracle. Its generated dependency is the validator's `twox-hash@2.1.4` with only `xxhash64` enabled. The linker's larger feature set has separate vector dependencies.

```sh
python3 -B audit/test_content_sum.py
python3 -B audit/content_sum.py --frames --gdb gdb VALIDATOR_PROBE_DIR
```

A private copy keeps the 32 initialized buffer bytes at their original alignment. A [total function](audit/content_sum/stripe.rt) reassembles the four native words on x86-64. The [proof](audit/content_sum/proofs/Lib.antt) recovers exactly the original bytes for every input. A swapped-byte mutation must fail and restoring it must recover identical executable and verdict bytes. The audit requires the strict executable, all ten upstream tests and word loads, multiplies and rotates in the inner loop. The application proof does not specify XXH64's full mathematical result. The [checks](audit/content_cases.py) compare all 64 bits against Cargo Rust, the same byte representation under rustc and system XXH64. They include prefix and incremental writes, unusual seeds, the state layout, short-input debug output and the low 32 bits stored by all 101 upstream frames.

`--frames` changes one dependency edge on a private copy of the generated ruzstd package. It checks the resulting validator against the same Rust programs and adds every single-bit trailer change in each of two frames. `--gdb` implies this option and counts actual XXH64 updates. The separate [validator execution](audit/content_frames.py) still has unproved dependencies, including the decoder ring buffer. Omit both options for just the strict checksum run.

### Strict ruzstd frame consumer and test suite

Use the validation probe, the isolated upstream data from [the Zstd setup](#reproducing-the-zstd-checks), the system Zstd CLI, libzstd and libxxhash. The [frame audit](audit/ruzstd_frames.py) checks complete and suspended decodes, including the actual validator and the divergent checksum policy of `decode_all`. The single-CPU timing option uses the DWARF corpus and tools from [the earlier comparison](audit/ruzstd_bench.py).

```sh
python3 -B audit/test_ruzstd_frames.py
python3 -B audit/ruzstd_frames.py VALIDATOR_PROBE_DIR --upstream --gdb gdb --bench
```

The validator's XXH64-only feature selection supports a strict executable and upstream harness without foreign codec calls. The [ring projection](audit/ruzstd_ring.py) preserves the original growth formula, copy width and spare sentinel using checked byte offsets. The twelve [history contracts](audit/ruzstd_claims.py) prove conditional termination, panic freedom and results for their stated domains inside the full decoder. The proof does not establish every caller's preconditions or complete Zstd correctness. The client checks that the verdict matches each executable, mutates two obligations in both library and test builds, restores the code and repeats the verdict. Original Cargo, staged Rust, projected Rust, the ordinary unproved translation and the checked client run twice. Compare all progress and state fields even when a retry advertises four consumed checksum bytes but advances the counter by zero.

`--upstream` additionally runs the actual 62 release tests. The [dev dependency](audit/ruzstd_frames/test_dependency.rs) passes the five tests' requests over a local socket pair to the exact locked Rust zstd implementation. The harness compares every encode and decode request and response with Rust. This test-only interoperation, the independent libzstd and libxxhash oracles and the correspondence to the original raw pointers are outside the proof. The original expected-panic test for dirty upper bits fails to panic in release. The checker requires the same failure, with no other differences in outcomes.

### Reverse Zstd bit reads and split sequence fields

Using the `ruzstd@0.8.3` release probe from [the Zstd setup](#reproducing-the-zstd-checks), run

```sh
python3 -B audit/test_ruzstd_bits.py
python3 -B audit/ruzstd_bits.py "$probe" --gdb gdb
```

The [reader audit](audit/ruzstd_bits.py) attaches [contracts](audit/ruzstd_bits/reverse/Contracts.rt.in) to the original eight methods and checks the stream cursor, padded 64-bit window, signed bit count and field values. A separate total loop proves successive triples against the whole little-endian input. It requires three widths per group, at most 56 bits per field, equally many output slots, fewer than 2⁶⁰ input bytes and at most 2⁴⁰ widths on x86-64. The private Rust client compares the window after each operation with a [bit-string model](audit/ruzstd_bits_cases.py).

The [frame audit](audit/ruzstd_frames.py) also installs the conditional contracts in the original module. It retains the same reader bodies and tests. [Two frames](audit/ruzstd_bits_frames.py) use a 64 MiB history to force actual 56-bit and 57-bit sequences with valid long-distance matches. With GDB, the audit checks both branches of the optimized comparison and observes the reader from Huffman weights, literals and sequence decoding. These traces and the byte comparisons establish coverage. The reader proofs assume the documented widths and available counter space at their call sites.

### Forward Zstd fields and one-bit returns

Use the same release probe and checked inputs as for the reverse reader.

```sh
python3 -B audit/test_ruzstd_forward.py
python3 -B audit/ruzstd_forward.py "$probe" --gdb gdb
```

The [five original methods](audit/ruzstd_forward_source.py) carry [contracts](audit/ruzstd_forward/forward/Contracts.rt.in) for an in-bounds cursor and an input bit length that fits in `usize`. Reads extract up to 64 bits from the low end of the little-endian input. The loop invariant relates each unaligned prefix, whole byte and final partial byte to the same field. An excessive width takes precedence over a short input. Both errors preserve the cursor and report the original fields.

The [audit](audit/ruzstd_forward.py) compares returned values, positions, remaining bits and complete messages against Rust and an independent integer model. Rewinding before the start and requesting zero bits exactly at EOF panic in the selected source. Subprocess checks distinguish Rust's abort and full bounds text from Rattle's illegal instruction and shorter diagnostic. The [frame audit](audit/ruzstd_frames.py) also installs these proofs in place. Its GDB trace identifies direct forward reads by return address in the actual FSE table constructor and checks for a one-bit return between observed calls. Constant-width calls can inline.

### FSE tables in the Zstd decoder

With the same release probe and Zstd CLI, run

```sh
python3 -B audit/test_ruzstd_fse.py
python3 -B audit/ruzstd_fse.py "$probe" --gdb gdb
```

The [focused audit](audit/ruzstd_fse.py) retains the original decoder, error types and two bit readers in private copies of their modules. This avoids enabling `fuzz_exports`. The [contracts](audit/ruzstd_fse/ruzstd/Contracts.rt.in) establish the empty and copied states, the modulo spread step and the exact baseline and width for a symbol with a positive frequency and a legal rank in a power-of-two table of 32 through 512 entries. For frequency `x` and rank `r`, the width is the table log minus `floor(log2(x + r))`. Adding any field of that width to the baseline stays in range. The decoder proofs connect the initial and subsequent entries to the reverse bit position, assuming the checked table shape, a legal current entry and room in the padding counter.

The proof of `read_probabilities` starts at bit four after the header. Its [grammar](audit/ruzstd_fse/Grammar.antt.in) specifies the narrow field with one-bit lookahead, both parts of the wider field and repeated two-bit runs of zeros. For a log limit at most nine and a bit length that fits in `usize`, success gives the decoded counts, total weight and byte count rounded up from the bit cursor. Failure gives the exact excessive log, excessive symbol count or failing read, including its requested and remaining widths and the prefix already stored. The previous lookup table and counters survive the parse. Seventeen parser faults must fail at the expected obligations in the library and its test build.

The [construction proof](audit/ruzstd_fse/ruzstd/specs/Lib.antt) covers every method and free function in the selected FSE decoder. For direct inputs with logs 5 through 9, normalized counts must be at least −1 and their magnitudes must sum to the table size. A zero log and an excessive alphabet have separate error contracts. The wire builder proves normalization itself. The table proof checks each rare slot, the order of ordinary slots under the actual spread permutation, termination while skipping rare slots, final counts, baselines and bit widths. Every resulting row satisfies the bounds for the next transition. The focused suite requires 71 wrong edits to fail in both builds.

An [integer model](audit/ruzstd_fse_cases.py) independently spreads every supported frequency, places the rare symbols at the high end and uses the next-state formula. Compare every entry, input byte count, decoded symbol, remaining bit count and partially built table on errors. Rebuilding can leave old entries. A two-byte table can also require a seventeenth bit of lookahead. These tests check the actual builder on both encoded and direct probabilities.

The [full comparison](audit/ruzstd_frames.py) installs the same contracts inside the codec. It also [locates four real tables](audit/ruzstd_fse_frames.py) in the entropy samples, checks their input slices with GDB and truncates each description inside a correctly sized outer block. Every disallowed four-bit accuracy code is exercised. Check the exact nested error, nine-byte cursor, unchanged output, empty checksum and validator decision separately.

### Huffman weight limits in full frames

The [wire fixtures](audit/ruzstd_weights.py) generate 252 through 259 explicit weights with interleaved finite-state entropy (FSE) codes. The two final exits in ruzstd can produce 256 and 257 weights. The implicit symbol then narrows to a byte. Both counts fail in libzstd. Keep the independent decoder result separate from the expected Bald reader and validator results.

Run `python3 -B audit/test_ruzstd_weights.py` for the wire checks. The [full comparison](audit/ruzstd_frames.py) sends the frames to all five builds, including valid and corrupt checksums. The [native reader](audit/zstd_native.py) and [fallback](audit/zstd_fallback.py) audits also exercise the affected tables with 4 KiB, 128 KiB and 4 MiB destinations.

### Huffman tables and interleaved weight decoding

Use the same release probe for the [Huffman audit](audit/ruzstd_huffman.py).

```sh
python3 -B audit/test_ruzstd_huffman.py
python3 -B audit/ruzstd_huffman.py "$probe" --gdb gdb
```

This client checks the [upstream readers and state updates](audit/ruzstd_huffman/ruzstd/Contracts.rt.in), including both interleaved endings, zero-bit state transitions, truncated nibbles, warm starts and the effects of errors on the next call. The [model](audit/ruzstd_huffman_cases.py) sorts code lengths and symbols, rebuilds the lookup table and predicts the state after each reverse read. In the temporary Rattle source, a named borrow lets the termination measure count weights independently of the FSE table borrow. A second build retains the original field expressions with aligned line numbers. The audit requires identical optimized executables and test harnesses. It also installs these contracts through the full frame comparison.

The [canonical table proof](audit/ruzstd_huffman/ruzstd/specs/Lib.antt) covers weight validation, calculation of the last weight, the rank counters and the complete canonical intervals. Each reachable lookup entry has a positive width bounded by the table depth. Symbol indices are narrowed modulo 256 exactly as in the upstream decoder. The construction and public builder have separate error and scratch-state postconditions.

### Zstd literal sections

With the same release probe, run

```sh
python3 -B audit/test_ruzstd_literals.py
python3 -B audit/ruzstd_literals.py "$probe" --gdb gdb
```

The [audit](audit/ruzstd_literals.py) compares sessions of actual header parses and raw, RLE, compressed and treeless calls. It records the entire output and Huffman state after errors. The [header proof](audit/ruzstd_literals/ruzstd/Contracts.rt.in) covers all five byte widths, exact fields, errors and values retained from a preceding header. The [generator](audit/ruzstd_literals_cases.py) includes all 256 first bytes, every truncation of each header, 16-bit jump lengths and invalid stop bits in each of four streams.

The [stream proof](audit/ruzstd_literal_streams/ruzstd/specs/Lib.antt) follows emitted symbols, the reverse bit cursor, partial output and the exact error. For four streams it requires each cursor to finish one table depth beyond the physical bits. For a single stream it permits a further overread on the last symbol. The count check includes bytes present on entry. The [caller conditions](audit/ruzstd_literal_streams/ruzstd/Contracts.rt.in) require complete declared source prefixes, bounded sizes and a usable table for nonempty treeless reuse. The full frame comparison also installs these contracts in the original module hierarchy.

The [full literal frames](audit/ruzstd_literal_frames.py) exercise three four-stream size formats and table reuse across four intervening block types. Concatenation tests check that reuse stops at a new frame and that earlier output survives a subsequent error. In addition to the one-stream overread, ruzstd accepts four streams with all symbols in the first and three empty outputs. The independent libzstd decoder rejects both. The native and fallback audits retain these cases with correct and damaged checksums.

### Zstd sequence sections

With the same release probe, run

```sh
python3 -B audit/test_ruzstd_sequences.py
python3 -B audit/ruzstd_sequences.py "$probe" --gdb gdb
```

The [client](audit/ruzstd_sequences.py) compares the original sequence parser and both optimized loops with [a separate decoder](audit/ruzstd_sequences_cases.py). Requests share headers, FSE tables and target vectors across calls. The response includes every sequence, the live decoder tables and the exact error, including on partial output. The [header contracts](audit/ruzstd_sequences/ruzstd/Contracts.rt.in) cover mode extraction, count, position and retained fields on short input. The [code contracts](audit/ruzstd_sequence_rows/ruzstd/Contracts.rt.in) check bases and widths for all 36 literal and 53 match length codes. GDB distinguishes packed and split extra-bit reads at 56, 57 and 63 bits in each loop.

The [trace relation](audit/ruzstd_sequence_rows/ruzstd/specs/Lib.antt) covers both sequence loops. It requires a positive count at most 98,047, a valid reverse bit reader over at most 128 KiB and either an uninitialized table or safe rows with in-range symbols for every active column. Run-length columns require bounded codes. The trace accounts for implicit leading bits, the order of all three states and the retained sequence prefix on exhaustion. Use the same client to check the proofs.

Twelve additional [negative tests](audit/ruzstd_sequences_mutations.py) change one optimized loop at a time. Each must break the expected proof obligations in both the executable's library and the test build.

The same client verifies `maybe_update_fse_tables` under the indicated input and table bounds. It checks byte counts, all three predefined distributions, custom FSE descriptions, RLE and repeat. An error keeps updates to earlier columns. In particular, an oversized LL or OF byte produces the ML diagnostic.

The public sequence decoder uses those contracts together. Given a valid positive count and ready scratch tables, the proof follows the exact table prefix, the first one in the final byte and the selected loop. Empty input or a missing stop bit returns nine skipped bits after the table changes. The prior record vector survives that failure.

The sequence client also changes each predefined table, RLE state, error selection, the table byte count, marker reads and the branch between the two optimized loops. Each of the 47 changes must fail with its expected proof diagnostics in both builds.

### Checked Zstd sequence execution

```sh
python3 -B audit/ruzstd_execution.py "$probe" --gdb gdb
```

Use the `bald-validate-compression` release probe. The [execution client](audit/ruzstd_execution.py) compares a [separate model](audit/ruzstd_execution_cases.py), three Rust controls and both raw and checked Rattle. It calls the selected `execute_sequences` over preallocated windows. Blocks share offset history, a dictionary, output counters and a complete physical ring including spare capacity.

The [contracts](audit/ruzstd_execution/ruzstd/Contracts.rt.in) check the repeat-offset permutation, every literal and match, the final literal suffix, output differences and precise failure state. They require a positive first history offset and positive encoded offsets, a 64-bit count without overflow, at least 33 address bits and room for the literals plus all match lengths. The sum must fit in u32. Logical bytes and status are proved under these bounds. Scratch allocation and the equivalence of spare writes to raw Rust are tested separately.

### Checked Zstd frame headers

Use the validation probe. The [frame header audit](audit/ruzstd_frame_header.py) compares all descriptor and window bytes, skippable frames, field truncation and the exact input suffix. The [contracts](audit/ruzstd_frame_header/ruzstd/Contracts.rt.in) cover the byte slice specialization, descriptor accessors and window calculation. The original generic reader remains a Rust and raw guest control.

```sh
python3 -B audit/ruzstd_frame_header.py "$probe" --gdb gdb
```

### Checked Zstd blocks

```sh
python3 -B audit/ruzstd_block.py "$probe" --gdb gdb
```

The [block audit](audit/ruzstd_block.py) sends whole block sessions to the pinned decoder. It compares input left after each read, headers, exact errors, literal and sequence buffers, entropy tables, offset history and the complete ring. The [independent model](audit/ruzstd_block_cases.py) includes raw and RLE blocks, truncated transfers and state reuse after failures.

The [contracts](audit/ruzstd_block/ruzstd/Contracts.rt.in) cover the three-byte header after transfer and the compressed body after transfer. They connect the literal, sequence and execution proofs. They require at most 128 KiB of compressed data, ready entropy tables, a positive first offset and sufficient space for the literals and the sum of decoded match lengths. The [byte-slice reader](audit/ruzstd_block_read/ruzstd/blocks/Contracts.rt.in) also covers the input suffix, short reads, raw and RLE writes, error variants and state transitions. The ring proof requires enough space for the transfer and one spare slot. Allocations and correspondence with generic readers and pointer-based Rust remain runtime checks. The [frame audit](audit/ruzstd_frames.py) installs the same block contracts.

### Checked DWARF codec and allocation limits

Use the probe, dependencies and release reach from the two previous sections. The pool and debugger flags are optional. The validator run uses both of its release codecs together.

```shell
python3 -B audit/test_dwarf_strict.py
python3 -B audit/dwarf_strict.py VALIDATOR_PROBE_DIR --pool FULL_REACH_DIR --gdb gdb
```

[The audit](audit/dwarf_strict.py) builds a strict executable with the complete, unchanged `bald-validate-compression/src/codec.rs` and its own miniz and ruzstd projections. The second strict executable puts the Zstd allocation guard in a separate checked function at the same call site. The [specification](audit/dwarf_strict/specs/Lib.antt) gives the exact decision on arbitrary bytes and limits. It distinguishes a window byte of at most 104 from a single segment with a size field after the dictionary ID. The latter must fit in the remaining destination. The proof includes truncation, little-endian padding, the two-byte bias and absence of overflow. Test magic, checksum, block validity, data production and the caller’s use of this result separately.

The [wire fixtures](audit/dwarf_segments.py) cover all four field widths for both the dictionary ID and the frame content size. They give the validator and input reader identical section bytes. Their policies differ for mismatched sizes and bad checksums. Check all replies against their respective Rust clients, including partially modified storage, metadata, destination guards and ordered diagnostics. The pool trace additionally checks both native entry points, fallback header reads and XXH64 updates. The translated pool uses an unproved runtime client. The broader validator `prepare` path, including `memchr`, stays in [the independent comparison](audit/dwarf.py).

### Strict Adler combination

Run `python3 -B audit/adler_combine.py` with the staged Rattle workspace and the locked Cargo dependencies. The [audit](audit/adler_combine.py) extracts the complete `adler32_combine` body and its modulus from zlib-rs 0.6.9. The [contract](audit/adler_combine/contract.rt.in) gives two results. For valid checksums (all four halves below 65,521) it proves the modular sum formula. For every pair of 32-bit inputs and every 64-bit length it proves the exact bounded reductions and final bitwise packing. The low half gets at most two subtractions, the high half at most three. Either can still exceed 65,535 for arbitrary inputs. Combining `0x0000ffff` with itself and length zero returns `0x0001000c`. Its low sum sets bit 16.

The [proof](audit/adler_combine/Lib.antt) must fail on a one-bit change to the final shift. Reducing the low sum again must fail just the unrestricted result. The audit requires a strict verdict, byte-identical code after restoration and two comparisons with locked release Rust and the [independent formulas](audit/adler_combine.py). This verdict covers combination alone.

### Checked checksum and framing functions

Run `python3 -B audit/codec_proof.py` in the same environment. This [separate verification](audit/codec_proof.py) requires a proved executable, including the unmodified scalar `adler32_rust` and its three helpers. The [specification](audit/codec_proof/adler/specs/Lib.antt) computes both sums over the byte list as natural numbers. The [invariants](audit/codec_proof/adler/proofs/Invariants.antt) and [proof](audit/codec_proof/adler/proofs/Lib.antt) relate those sums to the actual 16-byte unrolling, unchecked reads, reduction every 5,552 bytes, tail, packing and empty input. The Rust reference compares the extracted code with the Cargo public entry point. This is a proof of scalar code and the helpers shared with the vector path. The next experiment checks the packed implementation separately.

The same executable checks Bald’s encoder header for every byte level and the encoder’s separate combine implementation against the same two contracts. The size gate models `rayon::current_num_threads()` by a worker-count argument and covers the entire 64-bit size and ratio domain.

The [frame grammar](audit/codec_proof/scanframe/specs/Lib.antt) describes a six-byte Bald header and a nonempty sequence of blocks. A run-length block carries a single payload byte. Raw and compressed blocks carry the number encoded in the high 21 bits. Type 3 is reserved. A last block needs a further four bytes. The [scanner proof](audit/codec_proof/scanframe/proofs/Lib.antt) characterizes every successful length in both directions, including the first boundary in a longer input. It proves at least 13 bytes consumed and no more than the supplied length. The [splitter](audit/codec_proof.py) takes the exact loop and leftover-input check from `sharded_zstd` between the gate and worker dispatch. On success the slices form a complete partition into exactly `ceil(size / 262144)` frames. On rejection no such complete partition exists. The grammar treats bodies and checksums as opaque bytes. Decoder results and checksum validation are separate experiments.

For additional fixtures run `python3 -B audit/codec_proof.py --frames "$codec"` with the release zlib-rs reach. The [runtime checks](audit/codec_samples.py) include malformed blocks, all trailer truncations, extra frames, changed trailer bytes and the 16,384-frame limit. The option adds Bald streams produced with one and four workers and split independently using system libzstd. Check every returned slice and length against the original bytes and expected boundaries. Fourteen deliberate changes to arithmetic, unchecked loads, tags, final flags, widths, slice selection, leftover handling, count and ratio must fail verification. The original verdict and executable must then be reproduced byte for byte.

### Functional verification of the optimized Adler loop

Run the [packed comparison](audit/adler_vector.py) with the zlib-rs reach or standalone release report from above. It requires AVX2, BMI1 and BMI2, the pinned x86-64-v3 toolchain and GNU objdump.

```sh
python3 -B audit/test_adler_vector.py
python3 -B audit/adler_vector.py --bench "$codec"
```

The automatic translation retains dynamic dispatch and `align_to`. The [strict client](audit/adler_vector_source.py) enters immediately below the feature checks. Stock Rattle's `align_to` is unproved. The client uses the next aligned byte address, `split_at`, `as_chunks::<32>` and typed vector loads at the same boundaries. A Rust control keeps the original x86 intrinsics and applies the same split. Rattle uses the generated private packed operations with explicit bit casts and the same byte constants in place of opaque vector constants. All 19 packed functions have [totality and result contracts](audit/adler_vector/Contracts.rt.in). The public kernel proves the same statement as the scalar checksum for every 32-bit seed and slice, including the original seed on empty input.

The [byte sums](audit/adler_vector/ByteSums.antt.in) and [signed products](audit/adler_vector/Products.antt.in) recover the sum and descending weights 32 through 1 of each [32-byte input](audit/adler_vector/Stripe.antt.in). No adjacent weighted pair exceeds 16,065, so signed saturation preserves the sum. The [loop invariant](audit/adler_vector/Invariants.antt.in) accounts for the deferred shift by tracking the sum of previous low accumulators. At 173 vectors the high accumulator is at most 4,271,103,375. The [outer loop](audit/adler_vector/Loop.antt.in) preserves both residues modulo 65,521 through the aligned middle. The scalar proofs above supply the original prefix and suffix functions.

The runner requires a strict executable verdict with 256-bit multiply, shift and saturating-add instructions. Seven proof failures are required after changing the byte weights, shift, order of accumulation, low sum, permutation mask, final reduction and chunk bound separately. Restoring the source must reproduce the verdict and binary. Compare Cargo Rust, the split Rust control, the automatic unproved translation and the strict kernel twice against independent Adler values. [Samples](audit/adler_vector_cases.py) cover every prefix and tail length around the 173-vector step, bytes at individual positions, all-255 inputs, noncanonical halves, repeated updates and shard-size boundaries. The optional benchmark checks every process result after a warmup and two rotations on one CPU. The strict result concerns the focused kernel. Dynamic detection and the rest of zlib-rs remain outside this verdict.

### Checked AVX2 instructions

```sh
python3 -B audit/test_adler_assembly.py
python3 -B audit/adler_assembly.py "$codec" --gdb gdb --bench
```

The [assembly audit](audit/adler_assembly.py) uses the stock `asm fn` mechanism on x86-64-v3. The [reference](audit/adler_assembly/Helper.rt.in) calls the same extracted `helper_32_bytes` as the preceding proof, adapting its pair of residues to one scalar return register. The full kernel keeps the original alignment prefix, loop over at most 173 stripes at a time, intermediate reductions and tail. The separately built automatic release translation continues to use its ordinary SIMD operations. Rattle runs the reference in unproved builds.

The [instruction sequence](audit/adler_assembly/Code.antt) uses `vpsadbw`, `vpmaddubsw` and `vpmaddwd` on each 32-byte load. Its [proof](audit/adler_assembly/Machine.antt) checks the calling convention, memory addresses, the mathematical checksum recurrence with deferred sums, [lane order and horizontal reductions](audit/adler_assembly/Lanes.antt), [saturation](audit/adler_assembly/Packed.antt) and the exact quotient from multiplication by 2147975281 followed by a 47-bit shift. The machine code and reference have a unique answer under their shared contract.

Both the vector driver and the ordered shard decision require strict executable verdicts and the specified instruction sequence in the assembly symbol. Nine independent instruction changes must break proofs, including a shifted weight-table address, a wrong cursor increment and an off-by-one reciprocal. GDB checks the number of stripes passed to the actual machine code at each invocation. Timings exclude debugger runs and compare the two Rust controls, automatic translation, proved SIMD and proved assembly on one CPU. The proof covers the named code under Rattle's assembly model. It makes no timing or signal-handler guarantee.

### From independent pieces to the zlib trailer

Run `python3 -B audit/adler_shards.py "$codec"` under the same conditions as the packed comparison. This [strict client](audit/adler_shards_source.py) uses the preceding proofs together. It extracts Bald's shard width and the entire decision after the parallel collect in `sharded_zlib`, including `?`, `zip`, the fold and the big-endian trailer check. The only change in the decision is the path to the proved zlib-rs combine function.

The [contract](audit/adler_shards/client.rt.in) proves rejection when the collect fails. For an ordered list containing exactly the checksum of each decoded 256 KiB piece and the actual final tail, the [iterator proof](audit/adler_shards/Fold.antt) shows that the accumulator covers exactly the consumed prefix. The [combination lemma](audit/adler_shards/Join.antt) extends that prefix by the actual chunk length. Neither iterator can finish early under this hypothesis. Acceptance is equivalent to matching the Adler recurrence on the full buffer, and acceptance returns those same bytes. A second total function computes all the piece checksums with the packed kernel and [discharges the hypothesis](audit/adler_shards/Checked.antt) for arbitrary decoded bytes. It isolates the arithmetic from worker scheduling. The decoder, cancellation and ordering of Rayon results still rely on the runtime experiments above.

The [runner](audit/adler_shards.py) requires failures after changing either seed, reversing the arguments, charging the full shard width for the last chunk, ignoring a failed collect, changing byte order or halving the shard width. It requires an identical executable and strict verdict after restoration. Compare this build, the public Cargo checksum functions and their automatic unproved translation twice against [independent decisions](audit/adler_shard_cases.py), including flipped trailer bits, wrong sums, 65 full pieces and a tail. Exercise the original zip truncation on inconsistent list lengths separately. Those lengths cannot arise from a successful ordered collect.

## Slice-valued indexing

For a local `Copy` subscript with two `usize` fields, the [selector pass](src/range_index.rs) handles `Index` and `IndexMut` on a primitive slice or `str`. Rustc must resolve the subscript, receiver, inherent method and conversion to `core::ops::Range<usize>` in library and test builds. The source must borrow exactly the corresponding subslice. The generated module uses `#![dialect(Rust)]` and Rattle's `SliceIndex` on references. It delegates both `get` and `index` to the original range conversion, preserving inline attributes. Contracts describe the endpoints, bounds, selected contents and mutable writeback. This changes the trait interface. Use bracket syntax. Explicit trait calls and generic consumers depending on the old trait are outside this rule. Run `cargo test --locked range_index:: -- --include-ignored` for strict client and negative checks.

For an element selected by a local `Copy` ID, the [adapter](compiler/element_index.rs) recognizes `impl<T> Index<Id> for [T]` and its mutable counterpart. The [rewrite](src/slice_output/element.rs) keeps the original accessor body, inline attributes, tracking of the caller and argument order. Rattle cannot express this associated type on a slice. The translator therefore generates a small [Rust-dialect trait](src/slice_output/elements.rs.in) on the ID, with `T` as a parameter. This also lets Rattle distinguish several ID types for the same slice. Implementations on `Vec` keep their original trait. The change applies to bracket expressions on a borrowed slice, including arguments of compiler-identified assertions and printing macros. A private, single-arm item macro can supply the declarations. The compiler must identify each expansion, the same physical template and the rewritten methods in both configurations. Explicit calls, opaque macro inputs and unresolved trait bounds stop generation. All consumers need the corresponding rewrite.

Rust permits `Index::Output = [T]`. Rattle requires a sized output. The [compiler adapter](compiler/slice_output.rs) resolves each bracket to its actual trait, receiver and borrow mode. The [rewrite](src/slice_output.rs) moves the original two accessors to inherent methods and dereferences the borrowed result in place. It retains inlining, inherited caller tracking, the backing allocation and row boundaries. Re-exporting crates carry the same metadata, even when they contain no bracket expressions.

This changes the public trait interface, so all consumers must participate. The original case uses a `usize` subscript and returns `&Self::Output` or `&mut Self::Output`. The [generic case](src/slice_output/generic.rs) accepts direct delegation through `I: SliceIndex<[T]>`. Rattle spells the subject and its output as borrows. The generated accessor evaluates the receiver before the selector, then uses checked `get` or `get_mut` with the corresponding lifetime. A direct target bracket can evaluate the two in the opposite order. The fixtures check both reads and writes with side effects.

The [MIR comparison](src/slice_output/verify.rs) checks complete Rust bodies with optimizations off. Header and target names may change. The compiler can move the end of a temporary across the reborrow. A [separate check](compiler/slice_storage.rs) restricts this to an anonymous, single-use receiver or selector that cannot be observed after the call. The original assertion expansion supplies the failure text before bracket syntax changes. A local braced macro that expands to exactly one implementation can be materialized after checking its expansion and resolved identity. Opaque macros, explicit trait references, dependencies on the removed bound and different bindings under `cfg(test)` still block generation. The Rust comparison ends before emitting the target-specific borrowed form.

```sh
cargo test --locked slice_output::
./run test bald-ragged-table --release
./run compare bald-ragged-table fixtures/ragged.rs --release
```

The pass also accepts a resolved `[T]: Index<I>` or `IndexMut<I>` bound.
The Rust control keeps the original predicate and output projection, and
requires the standard slice selector at each use. A custom selector that
provides only `Index` fails this check. A direct method on `self` may return
the selected slice. The generated code calls that method exactly once.
This matters when the slice starts at an offset or the method has effects.
The [shifted view test](src/slice_output/tests/generic.rs) checks the
receiver, index and view in order, including a write through a subrange.

An importing crate can have a separate `#[track_caller]` function.
When all index accessors come from dependencies, the translator can
compare [resolved locations](src/script/locations.rs) on the original
and staged Rust source. It checks both build configurations. Tracked
declarations must stay intact and at the same position. A moved call
through an alias also fails, even if only tests contain the call.

## Ordering inherited bounds and qualifying methods

Two direct supertraits can inherit the same associated type while only one fixes its value. The [compiler adapter](compiler/precedence.rs) identifies a local path with that equality. The [translation](src/precedence.rs) can put that path first by exchanging two plain supertrait names. This preserves the set of bounds. It provides no guarantee about trait object layout across builds or languages.

A blanket implementation can also introduce a method with the same name as the intended operation. For a simple call on a named local, the adapter checks which trait rustc selected and whether the receiver adjustment is a single mutable borrow. The [source edit](src/precedence/edit.rs) names the selected trait method and passes the borrow explicitly. Both passes recheck the equalities, method identities and tracked inputs in library and test mode. Qualified Rust MIR must agree at optimization level two with inlining disabled. A [linked client](src/precedence/tests.rs) exercises both namesakes with different results.

## Equalities for fixed array storage

The [compiler adapter](compiler/array_projection.rs) finds bounds such as
`C: Capacity<Buffer<E> = [E; N]>` and uses of the corresponding field.
The [translation](src/array_projection.rs) keeps the projected field.
An identity implementation exposes the same buffer as an associated
type on a trait parameterized by `E`. Inline methods move the value or
borrow it in place. The generated code uses no pointer casts or auxiliary
allocation. The length parameter remains a const generic.

For a range bound the compiler must resolve every implementation in the
captured family to an array of the same element parameter. Sealed views
retain checked range indexing on that array. Library and test observations
must agree. This changes the available bounds, so the translator carries
`array-projections.json` through the graph and checks downstream Rust
metadata. The checks cover the captured consumers only.

The [linked test](src/array_projection/tests.rs) exercises zero-length
storage, non-copyable elements, pointer identity, mutable access and
single-element references. Run
`cargo test --locked -- array_projection:: --include-ignored --test-threads=1`
with the staged workspace. The linked test is explicitly unproved.
Rattle's theorem checker cannot yet handle these generic associated type
bounds.

## Integer trait constants on recursive types

Run `cargo test --locked -- scalar_values:: --include-ignored --test-threads=1` with
the staged Rattle workspace and Bazel. The linked check uses a provider, a
finite subtrait, a transitive consumer and a separate comparison program.
`generate hybrid-array@0.4.15 --release` exercises the same rule on registry
inputs. Generation checks Rust metadata. Use `probe` to check Rattle separately.

The [provider pass](src/scalar_values/provider.rs) follows resolved integer
constants whose implementations read the same constant on a direct type
argument. It checks every selected implementation and tracks other constants
that forward from that family. The generated trait uses hidden static functions
for these calculations. Only direct function results and test expressions may
call them outside the formulas. Unsupported operations, incompatible test
builds and cyclic references through `Self` stop generation.

The [consumer pass](src/scalar_values/consumer.rs) keeps compile-time reads
constant. For a local subtrait with a finite set of concrete implementations,
rustc evaluates the original values on each type. A generated supertrait
holds those typed constants. Rust then checks every emitted value and the
resolved caller, type arguments, result type and location of each use,
including repeated macro expansions. The library and test configurations
must agree on the table. The check covers the selected target and features.

This changes the provider's public API. Every caller must be translated
against the corresponding `scalar-values.json` and rechecked. An open
implementation set or an inaccessible type can leave a read without a
checked domain. The translator reports that read as unsupported.

## Boolean trait constants

`python3 -B audit/boolean.py` stages a three-library graph. It checks a re-export, alias, explicit override, inherited default and generic static calls. It compares both orders and inspects the two optimized functions. The command first requests the normal Rattle verdict. Any separately executed unproved case is labeled as such.

The [provider pass](src/boolean/provider.rs) handles a public unit struct with one Boolean parameter and a local trait. A parameter-dependent constant selects between unit enum variants and a second constant tests the result with the standard `matches!` macro. The pass emits both concrete impls and moves that default to each inheriting impl. Static functions keep their bodies in the trait. Fresh inline methods resolve the two possible concrete calls for a caller that still has a generic Boolean. Only rustc-resolved direct static calls on that owner and trait change. Independent code sharing the same spellings remains in place.

The declarations and providers must agree between the library and test build. Additional static calls and mapping functions can live in separate files that only one build reads. The translator checks both sets of compiler inputs before and after rewriting, records the configuration on each such site and repeats these checks when comparing a caller. It refuses a conditional difference within one file, or a test file the other build reads as data, including via `include_bytes!`. The [combined check](src/boolean/tests.rs) exercises the release client and the original `cfg(test)` test with forwarded iterator methods and a re-exported selector.

This changes the public trait surface. Every downstream crate requires the same translation and a separate Rust metadata check. Re-exporting crates carry the same `boolean.json` in their content digest. Generic bounds such as `Order<B>: ByteOrder` can cease to hold. Taking a function pointer on an unknown Boolean, qualified generic calls, unresolved expansions, changed bindings between configurations and generic associated constant reads are outside this pass. The other checks still apply to the concrete application.

## Associated constants on newtypes with a boolean parameter

The [compiler adapter](compiler/boolean_value.rs) recognizes inherent constants such as `pub const END: Self = Self(0)` on a single-field struct with one boolean parameter. It evaluates each of the two instantiations before and after translation. The [rewrite](src/boolean/values.rs) gives each concrete type the original constructor and lets an inherent constant forward a hidden trait's value. The caller can still use a constant in a pattern, a promoted borrow or another constant.

This narrows the generic API. A caller with an unresolved flag could select an unrelated trait's constant after the change. The translator checks which constant each use resolves to in libraries, tests and clients, including uses through re-exports. It also checks the order so that exchanging two reads in one expression fails. A use needs a concrete true or false flag. The generated package requires checking every new client. Run `cargo test --locked boolean::value_tests -- --include-ignored` for the Rust comparisons and the unproved Rattle execution test.

## Linux records and C unions

The [packed record pass](src/packed.rs) also handles direct `repr(C, packed(2))` and `repr(C, packed(4))` declarations. It uses rustc's field types and target layout, including through integer aliases. Naturally aligned integers, integer arrays and eligible `Copy` C records keep their types. For an integer above the cap, the byte wrapper uses the requested alignment. The replacement must reproduce every offset, including internal and trailing padding.

Primitive integer compound assignments work for a direct local record or a field of a directly indexed array or slice. The [compiler observer](compiler/packed.rs) requires built-in indexing and dereferences and the primitive operand types. For an indexed place the [rewrite](src/packed/edit.rs) evaluates the right-hand side first, takes one mutable reference to the aligned wire field, then reads, computes and stores once. Overloaded indexing and overlapping edits inside the moved index are refused.

For a private `#[repr(packed)]` record, the pass first requires rustc to report the exact field offsets in declaration order with alignment one. That fact belongs to this compiler and target. Generated code uses `repr(C)`, byte-aligned fields and compile-time size, alignment and offset assertions. Exported Rust-layout records and layouts that would move a field are refused.

The [ID wrappers](src/packed/nominal.rs) preserve the distinction between different integer types. A supported ID consists of one or more local, nongeneric, `Copy`, `repr(transparent)` tuple structs in one module over a signed or unsigned 16-, 32- or 64-bit integer. The generated type lives in the defining module, stores native-endian bytes, reconstructs the original ID through its constructors and delegates `Default` to that ID when needed. Ordinary, unpacked values keep their original type. The [regression client](src/packed/tests/ids.rs) checks 256 pairs, both offsets and a nonzero default under Rust and a strict Rattle verdict.

The [C union pass](src/packed/edit/unions.rs) requires an explicit exported, non-generic `repr(C)` union with public `Copy` members and `Copy, Clone` derives. The storage has the original size and alignment. It holds `MaybeUninit` bytes, including for a partial initialization, and a marker for the member types. A one-byte packed record can store a same-module union using an unaligned carrier. Loading that carrier makes an aligned copy before any typed read. The generated Rust-dialect accessors are ordinary source in the package. No native Rattle module or foreign library is required for these operations.

The caller must ensure the value read is initialized and valid. The translator supports direct construction, complete reads and an integer reached through direct fields of naturally aligned, non-generic C records. A pointer accessor lets the original unsafe expression select just that integer without reading the enclosing structs. Other projections, raw pointer bases, member assignments, destructuring, borrows, unresolved expansions and foreign by-value calls are blockers. Changing the field API requires translating every consumer. In a file with an active record, a union explicitly guarded by `cfg(target_pointer_width = "32")` can be masked while preserving source coordinates on this fixed 64-bit target. Each mask has a separate source digest.

The [formatter](src/callback_debug.rs) recognizes the built-in `Debug` derive on a named C record containing optional unsafe C function pointers. It keeps the calling convention and field types. Only the formatting argument uses the stored pointer as an address. Library and test inventories must agree.

```sh
./run probe linux-raw-sys@0.12.1 --release
./run compare linux-raw-sys@0.12.1 fixtures/linux_records.rs --release
# Use the two printed report directories in order, even when the proof failed.
python3 -B audit/linux_records.py "$probe" "$comparison"
```

The [test check pass](src/test_scope/checks.rs) handles direct two-argument type checks in a root `#[cfg(test)]` module. It [asks rustc](compiler/test_checks.rs) for the expanded anonymous constant, the resolved operation and its numeric operands. Both paths must resolve to those same types outside the macro. Only the second type is fixed to a primitive from a locked test dependency. The local equality constraint survives expansion. For a resolved `transmute` expression used solely to check size, a constant compares both `size_of` results. Rattle accepts the function item at MIR even for mismatched sizes.

The pass compares the library's Rust MIR and recompiles both test configurations with their original dependencies. It leaves unknown expansions alone. Tests include renamed constraints, a same-named unrelated function and an expansion with another assertion. A separate Rattle test target must reject changes in width and signedness. Plan entries record each pair of source names and types, the check and the expansion hash.

The dependency's own locked `libc` and `static_assertions` test inputs must be in Cargo's offline cache. The [audit](audit/linux_records.py) checks the captured inputs and translated driver, compares layouts, physical bytes and callback formatting, and disassembles the optimized accesses. It records proof failures before running an explicitly unproved executable. See the [results](../../../clanker-docs/rattle-integration.md#linux-records-and-c-unions).

### Addresses of C callbacks

Rattle's `ptr::fn_addr` accepts Rust function pointers. The [C address pass](src/fn_storage/c_address.rs) handles a local binding that already has a fixed, non-unwinding C function pointer type. On x86-64 Linux, the code and data pointers have the same representation. For a cast to `usize` or an alias of it, the pass first checks the original expansion against a safe Rust control with an intermediate `*const ()`. This keeps the integer cast explicit. For a raw target it keeps the declared pointer type. The generated code uses a bit-preserving conversion only for the pointer step. A [MIR comparison](src/fn_storage/mir.rs) requires one matching conversion per selected owner and type in each build. An implementation's definition hash distinguishes methods even when the compiler prints an anonymous implementation path.

The compiler tracks actual calls through C pointers separately. A library that invokes one gets Rattle's C linkage automatically. A final binary using those foreign calls needs the corresponding adapter and reviewed foreign contract for a proof. Merely inspecting the pointer does not request C linkage. No conversion guarantees a unique address or validates function pointers read back from integers.

### Formatting and hashing enums with C callbacks

The [enum pass](src/callback_debug/enums.rs) replaces compiler-provided `Debug` and `Hash` on enums with unit or single C pointer variants. It preserves the default declaration-order `isize` tags. Formatting uses `debug_tuple` for a payload, and hashing writes its address as a `usize` after the tag. Spelling out the tag write matters for user-defined hashers that observe the kind and order of writes. The emitted implementations leave pointer types and function calls intact. Other payloads, nonstandard tags and attributes that could change the representation are outside this rule.

### Borrowed callback environments

The [compiler adapter](compiler/erased_callback.rs) detects a local C function that accepts a raw pointer to a boxed `dyn FnMut` with one late-bound lifetime. In Rust a cast can narrow that lifetime just before an explicit `transmute` to a C callback taking `*mut c_void`. Rattle rejects the intermediate cast. The [lifetime pass](src/fn_storage/erased.rs) spells out the same `for<'a>` binder as the original function in both intermediate pointer types.

The compiler must resolve the intrinsic, the direct function, the original higher-ranked type and the final pointer. The only mutable temporary that can change is the reified function pointer, used exactly once by the next instruction. The [MIR check](src/fn_storage/erased.rs) permits a move in place of a copy of that pointer. Both build modes must agree on all sites and on the rebound signatures. No call, closure, pointer arithmetic or foreign boundary is replaced. The validity of the erased pointer, callback arguments and captured environment remains the caller's responsibility.

### Shared Rust callbacks across workers

The [compiler check](compiler/shared_callback.rs) recognizes a private record holding a raw pointer to a shared `dyn Fn` with `Sync`. It requires explicit `Send` and `Sync` implementations on the record and traces the lifetime erasure back to one borrowed parameter. The [rewrite](src/shared_callback.rs) stores the bits in `MaybeUninit` of a reference. The static lifetime in that storage type does not establish a live reference. An unsafe conversion borrows the callback only for the direct invocation. The translator checks the receiver, input and output types, size, alignment and every record field offset again in both library and test builds.

This rule requires review. It preserves the caller's obligation to keep the callback alive until all workers finish. It cannot show that the workers synchronize correctly. Also, the current Rattle runtime terminates the process on panic even inside `catch_unwind`. See the [reservoir experiment](../../../clanker-docs/rattle-integration.md#shared-callbacks-in-the-thread-reservoir).

### Private cyclic ownership

Rattle's Rust dialect lacks `Arc::new_cyclic` in this toolchain. The [translator](src/cyclic.rs) accepts one direct call with a typed weak parameter and a concrete private payload. It checks [compiler identities](compiler/cyclic.rs) for standard handles, their fields and associated operations in library and test code. It compares the callers' unoptimized Rust MIR after mapping the two generated handle types and three inherent operations back to the standard definitions. It also checks the pointer and optional pointer layouts in Rust. An exposed field, explicit representation on the holder, raw handle, unrecognized generic operation or disagreement between builds blocks this rule.

An upgrade may use the standard `Option::map_or_else` with two local closures. The checker requires the same closure definitions, compared bodies and an unchanged result type. The linked [test](src/cyclic/tests.rs) checks both branches, the payload's destructor and the last weak upgrade. Function items and other methods named `map_or_else` do not qualify.

The [helper](src/cyclic/owner.rs.in) uses one allocation with two atomic counts. The builder starts with an observer and zero owners. A successful construction publishes the value with release ordering, and an upgrade acquires only a nonzero owner count. The last owner retains the implicit observer through destruction. **Review the unsafe code separately.** Caller comparisons exclude the helper and cannot establish its memory ordering, lifetime safety or behavior on every scheduler. Rattle aborts on panic.

Run `python3 -B audit/cyclic.py` with the pinned Rust toolchain, the workspace's Loom dependencies cached for offline builds, and the prebuilt Rattle libraries. The [audit](audit/cyclic.py) runs the original and generated Rust code with AddressSanitizer, checks storage and unwinding in Rust, and exercises the generated threaded code in Rattle. The bounded Loom model substitutes tracked counters and adds an allocation tracker. Four mutations test the model's sensitivity to weakened publication, upgrade, final release and missing reclamation.

Run `python3 -B audit/jobserver.py target/reach/.runs/<run-id>` on a complete release survey with a translated Linux jobserver, glibc, `strace`, `nm` and `objdump`. The [audit](audit/jobserver.py) checks all source edits, bindings and library dependencies before linking the [client](fixtures/reach/jobserver.rs). It checks the linked adapters, including the SysV vector register bound for the variadic call to `fcntl`. The [descriptor tests](audit/jobserver_calls.py) run both priority policies with real pipes and FIFOs. They check the exact multiset of token bytes, shutdown of the weak callback, inherited flags, private nonblocking opens and failure paths including an injected error at each `fstat`. Rattle adds `O_NOCTTY` on open, which has no controlling-terminal effect on pipes or FIFOs. Both audits execute unproved code.

### Loader argument handoff

Run `python3 -B audit/loader_replay.py target/reach/.runs/<run-id>` for the translated Linux loader. The [audit](audit/loader_replay.py) checks the exact qualification of `ToOwned::to_owned` on a borrowed `OsStr`, command imports, C ABI and release graph. A [single-use client](fixtures/reach/loader_replay.rs) inherits a descriptor containing already expanded command-line arguments. The [trace check](audit/loader_calls.py) requires `F_GETFD` before reading, exact byte counts, one close after transfer, and no reopening of a response file. It covers successful replay with and without a program name, non-UTF-8 program names, truncated and invalid data, rejected options and untouched extra arguments. The executable is unproved. This tests the companion's public `replay` function. It does not start a plugin or replace the linker process.

## Linux system calls and process IDs

Rattle's [Linux API](https://github.com/anthropics/rattle/blob/3237c1496/rattle/library/std/src/os/linux.rt) accepts slices, checks request-specific conditions and returns raw kernel results. Its [libc example](https://github.com/anthropics/rattle/blob/3237c1496/rattle/tests/ffi/libc/src/main.rt) uses C declarations. Keep the C ABI for a caller that relies on libc semantics or an optimized libc implementation. Replacing a call based on its name can break a `-1` check, thread-local `errno`, cancellation or a vDSO fast path.

For anonymous allocation, native Rattle exposes [`map_pages`, `unmap_pages` and `remap_pages`](https://github.com/anthropics/rattle/blob/3237c1496/rattle/library/core/src/operations.rt#L81-L92). The [native example](audit/linux_pages.rt) is callable from a Rust-dialect module. Run `python3 -B audit/linux_pages.py` with the staged library objects and `strace`. This checks the dialect boundary, mapping flags, data preservation on growth and addresses released after both success and failure. It also checks the runtime's own huge-page advice. These operations choose the flags and advice internally. Keep explicit calls when callers control either of those or map files. The example is unproved.

Run `python3 -B audit/linux_std.py target/reach/.runs/<run-id>` with a completed Bald release survey and the same `RATTLE_ROOT`. It needs the prebuilt library objects and `strace`. The [audit](audit/linux_std.py) groups generated declarations by linked symbol, counts exact matches in the public Linux module and lists direct and forwarded workspace consumers separately. The direct report reconciles the plan with Cargo's actual target units. `workspace_dependencies` lists all workspace packages with a direct edge to the selected `libc` unit, including the binary. `workspace_consumers` lists those with recorded imports, `workspace_inactive_dependencies` those with checked evidence that the dependency was unused, and `workspace_dependencies_without_record` those where the demand remains unknown. A dependency can be blocked before the translator gets to examine it.

The report also groups workspace imports by symbol and identifies consumers whose only declarations are integer constants, primitive integer aliases or C scalar re-exports. Other uses without a symbol, such as inline code, remain separate. Exact names are candidates for review. Tests and libraries with later blockers can contribute declarations. It also executes a [Rust/glibc client](audit/linux_std_host.rs) and a [Rattle client](audit/linux_std_calls.rs) and compares the traced descriptor operations and each API's expected results. The Rattle executable is unproved.

Run `python3 -B audit/linux_imports.py target/reach/.runs/<run-id>` to inspect the original workspace packages with a direct Cargo edge to `libc`, even where Rattle failed on an earlier dependency. This [separate check](audit/linux_imports.py) needs the matching compiler adapter, `rustc-dev` and the locked Cargo sources offline. It reruns the release `cargo check` in a fresh target directory. The [wrapper](audit/linux_capture.py) also invokes the translator's resolver on each selected source with Cargo's original flags and externs. It keeps that output separate and always gives the actual Rust compiler its original arguments.

The audit compares the target package IDs, features, source directories and reported profile values with the survey. Each inspection must use the selected `libc` metadata. A target with no loaded direct dependency has to repeat that result with the metadata withheld. This covers non-test builds only. The `constants` field preserves the defining module, the Rust integer type and the exact decimal value. A constant import by itself does not identify a call site. An unresolved item remains listed under `unsupported` with no guessed C name. The counts measure what the Rust source requests before dead-code elimination. Neither a successful check nor a name match implies that a call ran, or that Rattle supplied a compatible implementation.

Run `python3 -B audit/linux_random.py` to compare four calls to `getrandom` with the same lengths and flags on the host and in a Rattle verdict. The [audit](audit/linux_random.py) records only call metadata and return codes. It allows different syscall counts on hosts with a vDSO fast path. Invalid flags check each error convention. A zero-length buffer succeeds in glibc and fails the Rattle wrapper's proof obligation.

Run `python3 -B audit/linux_socketpair.py` on x86-64 Linux to compare the [LTO worker's channel](../../../crates/bald-lto-process/src/lib.rs) with a [Rust-dialect caller](audit/linux_socketpair.rs) of `std::os::linux::socketpair`. The check requires a Rattle verdict and rejection of two invalid calls. With `strace` and `prlimit` it compares close-on-exec, two-way I/O through `File`, descriptor ownership, EOF, descriptor exhaustion and four injected errors. The check stops before spawning a worker.

Run `./run reach bald bald-lto-process --release` and pass the resulting run directory to `python3 -B audit/lto_worker.py` to exercise the [worker](audit/lto_worker.py) itself. The audit also accepts a full release survey with the same successful dependency closure. It checks the shared child handle, the affinity hook comparison and the native binding evidence before and after execution. It builds the [same client](fixtures/reach/lto_worker.rs) against the captured Cargo dependencies and the generated Rattle libraries with fallback disabled. The Rattle executable is unproved.

The single-threaded client narrows the parent's CPU mask after recording the original one. Both the prestarted child and the child launched through `exec` must report the original mask over the socket. Only the prestarted child inherits a marker environment variable. The check covers normal replies, nonzero exit, kill, drop, cancellation before use and a second session after consuming the prestarted worker. It requires EOF and checks for unreaped children. Each program runs twice under the available CPU mask, one CPU and the first and last CPUs together, skipping duplicate masks. This exercises worker management without running an LTO plugin.

For the jobserver's descriptor checks run `python3 -B audit/linux_fd.py` on x86-64 Linux. This compares [direct Rust-dialect calls](audit/linux_fd.rs) to `std::os::linux::fcntl_getfl` and `fstat` against [glibc](audit/linux_fd.c), the parent process and the recorded syscalls. The C build checks the size and three field offsets of `struct stat`. The Rattle call requires a 144-byte initialized slice. The audit covers a file, both ends of pipes and FIFOs in blocking and nonblocking mode, and invalid descriptors. The executable must match the stock compiler's verdict with fallback disabled. Rattle's default tactic checks the caller's obligations. A 143-byte buffer and passing `F_GETFD` to `fcntl_getfl` must each fail their own proof goal. The contract records the request and response. The observed record values and error conventions are empirical. The translator retains the C calls and their `errno` effects.

```sh
./run probe rustix@1.1.5 --release
# Set probe to the directory printed by the probe.
python3 -B audit/linux_calls.py "$probe"
python3 -B audit/rustix.py "$probe"
```

The [syscall pass](src/linux.rs) recognizes one direct `core::arch::asm` import and an exact family of x86-64 Linux calls. The [rustc observer](compiler/linux.rs) checks the lowered template, operands, types, clobbers and options. Source validation also fixes the register order, including `r10` for argument four. It checks every active expansion in both builds. The Rust comparison reexports the original `asm!` through the new name and requires unchanged qualified MIR.

The generated `rt_linux` Rust-dialect macro evaluates its pointer arguments once, in order. It calls a separate [native archive](src/linux/native.rs) using the C ABI. Each routine executes the original assembly, including the `readonly` or nonreturning form where applicable. The return register carries the kernel result, including negative error values. The generator checks the emitted instructions, symbols and relocations. This preserves the direct syscall while adding a function call. The imported function has no verified contract. Other assembly forms are outside this rule.

The [process helper](src/command/lib.rt) gives `Command::spawn` and the libraries that borrow a `std::process::Child` a single opaque child type. The [observer](compiler/process.rs) accepts a shared parameter only when the callee uses it for direct calls to the inherent `id` method. The translator checks the method, parameter index and helper digest again at the caller. The Rust implementation and the operating system remain foreign dependencies.

The [owner check](compiler/command_child.rs) follows a child created by `spawn` into an untyped local via `?`, a checked error conversion followed by `?`, or `unwrap()`. It accepts direct `id`, `kill` and checked `wait` calls, and a shared borrow passed to a checked ID reader. Host Rust still owns the process object and caches the result of `wait`. Accessing the child’s fields, capturing it in a closure or reading its layout stops the rule.

The [storage check](compiler/command_store.rs) accepts a move into a private tuple variant with a single `Child` field. It identifies the constructor and the variant patterns by their resolved definitions, then checks each method on the borrowed child. It follows fields through enclosing records and rejects explicit representation contracts, public fields containing the variant, foreign signatures and observed layout queries in the translating crate. The generated owner has no guaranteed public layout. The [linked test](src/command/store_tests.rs) runs two children and checks that each owner reads and reaps the right one.

A [checked owner method](compiler/command_reap.rs) can return `io::Result<ExitStatus>` from a match. Each success must come from a tracked child’s `wait` or from mapping an integer through the Unix `ExitStatusExt::from_raw`. An error conversion may follow the map. The owner can inspect success or the error before returning the result. The [comparison](src/command/reap_tests.rs) checks the distinction between a missing child and an interrupt, plus signal and exit code handling. These checks do not establish an ABI for the enclosing type or verify arbitrary consumers in other libraries.

The [two-library check](src/command/child_tests.rs) runs the original Rust and translated clients. It checks normal and nonzero exits, a failed exec, two simultaneous child handles, PID handoff, killing and repeated reaping. The executable uses foreign calls and runs without a verdict.

The [opaque pointer pass](src/opaque.rs) requires a private, pointer-only, transparent wrapper over `c_void` with the observed layout. A `MaybeUninit` field preserves the marker layout without adding a destructor. The [conversion pass](src/opaque/conversions.rs) checks the concrete, pointer-only `From` implementation before adapting an immediate `into` call. The [dispatch pass](src/fn_storage.rs) requires a matching function pointer type before storing a function item behind an opaque pointer. No pointer is converted through an integer.

The [borrowed path pass](src/standard/path.rs) replaces the standard conversion from `str` to `Path` with `::std::path::Path::new`. It handles a local `&str` receiver or a function item passed to the standard `Result::map`. The [compiler adapter](compiler/standard.rs) checks the receiver, trait and destination constructor. Library and test MIR must agree except for the identified function item in the call or map. [Native clients](src/standard/path_tests.rs) checked byte preservation and the original data pointer for six inputs, including embedded NUL, Unicode and redundant separators. They also checked where invalid UTF-8 failed.

The [method pass](src/standard.rs) handles specific resolved calls on nonzero numbers, borrowed or owned OS strings, and a primitive `str::bytes` call in an exported literal macro. It qualifies the macro's forwarder through `$crate`. Both library and test builds must retain their optimized Rust instructions. Even a changed panic message fails this comparison.

The [wrapper audit](audit/linux_calls.py) requires `strace`. The [public API audit](audit/rustix.py) uses `taskset` to check the selected CPU. Both check the generated inputs, record strict failures and exercise separate unproved targets with fallback disabled. See the [Linux results](../../../clanker-docs/rattle-integration.md#direct-linux-system-calls).

### Linux path exchange, publication and signal cleanup

Run the following commands on x86-64 GNU/Linux with the same isolated `RATTLE_ROOT` and Bazel library results as the survey. The runtime checks use `strace` with syscall injection. The cleanup test also needs Linux pidfds, Python signal masks, `nm` and `objdump`. Set `run` to the complete `reach bald --release` report directory. A failed whole-linker survey is usable if the selected packages and their complete dependencies passed MIR.

```sh
python3 -B audit/linux_exchange.py
python3 -B audit/linux_signals.py
python3 -B audit/linux_rename.py "$run"
python3 -B audit/output_cleanup.py "$run"
```

The first three checks require Rattle proofs for the Rust-dialect callers. For a faster check of ordinary renames, `audit/linux_rename.py` also accepts the report directory from `./run probe bald-output-rename --release`. That probe covers just the one package. They compare the executable to the checked verdict and run those exact bytes. Their negative controls must fail the specific path or signal precondition. The proofs cover the caller obligations under the installed library contracts. File identities, kernel responses, signal delivery and syscall sequences are runtime observations.

The [rename rule](src/rename.rs) preserves the ordinary Linux `rename` syscall. Rattle's `std::fs::rename` uses `renameat2` even with zero flags. When that syscall is unavailable, a program that falls back from an atomic exchange to two ordinary renames would encounter the same failure again. The [helper](src/rename/src/lib.rt) calls the public `std::os::linux::rename` and converts a negative result into an I/O error. It handles paths under 384 bytes on the stack. Its inputs must fit Linux's 4,096-byte path limit including the final zero. Longer paths are diagnosed before entering the kernel. It preserves the returned error and makes no promise about libc's thread-local `errno` after a standard-library call.

The generated helper includes [contracts](src/rename/specs/Lib.antt) and [proofs](src/rename/proofs/Lib.antt). The body uses the Rust dialect except for [one membership check](src/rename/src/nul.rt) in native Rattle. Its slice comparison supplies an equality contract. The proof checks that this predicate detects internal zeros, each terminated path equals the original bytes followed by exactly one zero and the raw syscall receives two valid C strings. The predicate and the routine that appends the terminator are marked `#[total]`. Five negative tests separately change the final byte on the heap or stack, the size limit, the byte searched for and the combination of the two path checks.

Rust must resolve the call to the real standard function and agree on both argument types in the selected library and test configurations. Supported forms are standard strings, OS strings, paths and their shared references. The rule declines custom conversions, indirect calls, explicit type arguments, macros and ambiguous sites. The [Rust comparison](audit/linux_rename.py) checks both the generic helper and the translated library's public function. It verifies raw path bytes, errors and object identities with `renameat2` disabled.

The [output check](audit/output_cleanup.py) compares the selected Cargo library and the translated library. It exercises atomic exchange, moving the predecessor aside, rollback and failures during recovery. The [sweep audit](audit/sweep.py) checks the spelling of working and rollback paths, the ten-minute age threshold, signal-zero liveness checks, restoration of stale outputs and the 128-entry device limit. It checks directory state and syscall traces independently. On x86-64 Linux the original removes a file with `unlink` and the translation uses `unlinkat(AT_FDCWD, path, 0)`. It checks thread affinity and nested signal masks around `SIGINT`, `SIGTERM`, `SIGHUP` and `SIGBUS`. It sends signals only to its own children in private directories. One child deliberately faults on a shared page past the end of an empty test file. This avoids filling a filesystem. The [client](fixtures/reach/cleanup_client.rs) uses a test-only `explicit_bzero` call to force that store. This last audit runs an explicitly unproved translation of the larger output library. These observations leave concurrency, async-signal safety and the foreign contracts open.

### Raw Linux descriptors and early exit

Rust implements `IntoRawFd` for `i32` by returning the number. The installed Rattle dialect has the trait, but lacks that implementation. Adopting the number as an owning descriptor could close it or reject a value like −1. The [adapter](src/raw_fd/adapter.rs) has one transparent field and no destructor. Only the original operation can close the descriptor.

The [compiler check](compiler/raw_fd.rs) looks for a direct call to a safe Rust function with a single type parameter bounded by the standard trait. It [follows moves](compiler/ref_flow.rs) in the generic function's MIR. The only permitted use of the type parameter is to consume the argument through the standard conversion. The check also inspects both conversion bodies. It requires an identity copy on the original integer and a copy of field zero on the wrapper. An address observation, type query, alternate call, promotion or destructor prevents this rewrite.

The [pass](src/raw_fd.rs) accepts unadjusted local names, constants and integer literals. Library and test configurations must agree on the sites. The final staged code must still resolve to the checked calls with exactly the expected arguments. The compiler also records the resolved path and signed value of every constant. When it rebuilds one direct supplier from C declarations, the new crate identity changes Rust’s definition hashes. The [binding check](src/resolve/bindings.rs) compares all imports and qualified MIR with the original supplier, then checks the final calls twice, once with each set of metadata. The report records the mapping between old and new constant identities. Both configurations must agree. There is no change to owning handles, function signatures or foreign imports. The [tests](src/raw_fd/tests.rs) cover a separate provider and an aliased import, negative values and both signed extremes. Unreviewed call shapes can still fail during generation or MIR checking.

Run `python3 -B audit/subprocess_exit.py "$run"` on x86-64 GNU/Linux for a survey where `bald-subprocess` passed MIR. Use the same Cargo cache, Rattle workspace and compiler. This [audit](audit/subprocess_exit.py) requires a C compiler, `readelf`, `strace` and access to the test processes' descriptor tables through `/proc`. It rebuilds the [original fork test](../../../crates/bald-subprocess/tests/fork.rs), then compares the same [driver](fixtures/reach/exit_client.rs) with the selected Rust libraries and the generated Rattle libraries. The linked comparison is unproved.

The [host checks](audit/exit_calls.py) cover exit codes, signals, a live second thread, the completion byte, closure of a pipe without notification, and release of an inherited file lock. A control socket keeps the child alive while the audit checks the parent exit and both standard output descriptors. For the fallback the launcher temporarily sets only the forked child's open-file limit to zero, after checking the kernel's credentials for the socket message. This exercises both raw descriptor closes when the redirect cannot open `/dev/null`. The [page check](audit/exit_pages.py) verifies the loader callback and header layouts against [C declarations](fixtures/reach/exit_headers.c), then compares the relative addresses and lengths of observed `MADV_DONTNEED` calls against each executable's own nonwritable load segments. It infers the load address from the first release and covers the main executable only.

## Cargo names and inactive macro entries

The [dependency pass](src/aliases.rs) keeps Cargo’s local crate name on each edge during Rust analysis. A dependency imported under two different names by different clients still has one package identity. At the end of generation a private root declaration introduces the alias. An exact unconditional `pub use alias;` becomes `pub extern crate target as alias;` in place, preserving the public name. Renamed development dependencies, collisions with module members, and ambiguous or conditional reexports stop the pass.

The [compiler check](compiler/aliases.rs) compares module membership throughout the crate, including names imported into nested modules. Both library and test builds must keep their input sets, expanded tokens after reversing just those declarations, and fully qualified Rust MIR. The [tests](src/aliases/tests.rs) exercise absolute and nested paths, a downstream caller, and a dependency selected by the workspace lockfile.

The dependency checks use the translated Rust metadata already selected for the caller. This matters when a renamed dependency supplies a generated slice-indexing operation. Reopening its original metadata would hide that operation from the final namespace and MIR checks.

The [attribute pass](src/emit/attributes.rs) masks an inner `crate_name` literal only if it names the selected Cargo unit. The [macro pass](src/emit/disabled.rs) considers attributed `NAME;` entries and inline modules containing a union in item macro arguments. It examines active source files and asks rustc to evaluate each configuration in both library and test mode. Entries enabled in either build stay in the source. This handles cases where Rattle parses a platform-specific fragment before filtering it.

Both comparisons check the expanded tokens, including literal contents, and Rust MIR. Some macro repetitions leave empty statements when Rust drops the entry. If and only if removing parsed `;` or `{;};` statements from the original expansion accounts for the whole difference, the pass compares MIR with level 1 optimizations to let rustc remove unit temporaries. Otherwise it compares unoptimized MIR. `checked crate attributes` records edit locations, source hashes, predicates, counts of empty statements, MIR levels and digests. Source observed by `stringify!` or `include_str!` can make the check fail. The generated copy keeps its coordinates for ASCII edits.

## Local traits on borrowed paths

The [receiver pass](src/whole_receiver.rs) handles a local trait implemented directly on standard `Path`, `OsStr` or `CStr` with plain shared methods. Rattle represents these unsized types through their borrows. The generated trait requires `Copy`, receives `self`, and is implemented on the original shared references. A generic `P: ?Sized + Trait` with one `&P` input becomes `P: Trait` with input `P`. No conversion or caller body is replaced.

The [compiler check](compiler/whole_receiver.rs) collects every affected method and generic signature in both builds. It compares typed expressions and patterns, resolved operations with type arguments, literal and operator payloads, and the adjustments rustc inserts. It accounts for the changed meaning of a type parameter and the shared reborrow at that particular argument. A [callback check](compiler/receiver_callbacks.rs) records an additional shared indirection when a closure captures the argument instead of its referent. It only permits this in a direct local callback whose consumers invoke or forward the argument without inspecting it. Tests include observing the callback size, moving the callback into a box and observing the type of `Self`.

This changes the public bound. Inferred callers passing the original shared borrow are the intended clients. Explicit pointee type arguments, an additional implementation or a caller relying on a different coercion need a new check. The type comparisons provide evidence for this translation and do not prove equivalence.

### Generic C string arguments

The standard library has a reference form of `CStr` without a matching form of `AsRef<CStr>`. The [C string pass](src/whole_receiver/c_strings.rs) replaces the compiler-resolved bound on a sized type parameter with a generated [Rust dialect trait](src/whole_receiver/views.rs.in). It preserves the input types and the original `.as_ref()` expressions. The [adapter](compiler/receiver_views.rs) checks the new method identity and reinstates the corresponding standard trait and type arguments for comparison. All original expression and pattern records must still match.

The supported inputs are `CString`, `&CStr`, `Cow<'_, CStr>` and shared or mutable references to supported inputs. The generated trait changes the public bound. The pass refuses an existing local `AsRef<CStr>` implementation, an unsized parameter or a different inventory of bounds in the test build. Additional external implementations require separate checks. Both this pass and the local receiver pass are automatic and report the restriction when used.

## Borrowing paths and OS strings

For a non-generic local owner with a shared `Deref` to Rust's `Path` or `OsStr`, the [view pass](src/dyn_views.rs) uses Rattle's `DerefUnsized` and a lifetime-bound reference. It checks both Rust configurations, preserves the original method body, and records the digest of the Rust tree after earlier changes. It refuses explicit dereference method calls, mutable variants of these two types and ambiguous implementations. A caller relying on the generic Rust `Deref` trait can still fail in Rattle.

When a C declaration crosses a chain of crates, the [binding check](src/bindings/shared.rs) recompiles intermediate dependencies with both variadic and fixed signatures. Rust’s standard library has no `DerefUnsized` trait. For this check the translator saves the Rust source immediately before it changes the trait, including all earlier edits and generated dependency metadata. It runs the same [dereference checks](src/dyn_views.rs) again on a private copy in both Rust configurations. It also reapplies the final type identity alias, when present. The recorded edits and the entire regenerated source tree must match the published package before the binding check can use the Rust copy. An older reference from before a callback or pointer rewrite cannot serve as this copy.

```sh
./run probe tempfile@3.27.0 --release
python3 -B audit/temp_paths.py "$(realpath target/selection)"
```

The [client](audit/temp_paths.rs.in) checks address identity, OS bytes, file cleanup and publication. The audit requires the same GNU declarations and Linux helpers as the locked Cargo graph. The unproved runtime comparison uses an isolated working directory for each execution. It stops if the proof blocker changes.

## Packed integer records

The [compiler adapter](compiler/packed.rs) obtains the resolved record, fields, sizes, alignment and offsets. The [rewrite](src/packed.rs) uses one-byte-aligned storage and native-endian loads and stores. It emits constant layout checks for every record and field. A per-package registry travels through re-exports so an unchanged intermediary still supplies the right Rust metadata. Direct construction needs the defining crate in scope. Consumers and the comparison driver are type checked against the changed graph. These generated types have a different field API.

The original one-byte case covers explicit, nongeneric, named `#[repr(C, packed)]` records containing byte arrays and signed or unsigned 8, 16, 32 or 64 bit integers. The [Linux record extension](#linux-records-and-c-unions) also supports other packing limits and selected nested fields. Changes to the interpretation of the same field expression in tests, raw addresses of wrapped fields, field patterns on those fields and foreign by-value interfaces are blockers. A primitive compound assignment is supported on a simple local place with only built-in reference dereferences. Evaluate the RHS before reading the place, as Rust does. Indexed places, user-defined dereferences and overloaded updates need separate evidence.

```sh
cargo test --locked packed:: -- --include-ignored --test-threads=1
./run reach bald bald-elf-abi bald-elf64-view bald-elf-image-headers bald-coff-types --release
elf=$(readlink -f target/reach/bald)
python3 -B audit/packed.py "$elf"
```

The client uses all eleven packed ELF records, including checked narrowing, offsets, addends and symbols at eight starting byte offsets. The audit checks optimized 16, 32 and 64 bit loads and a 64 bit store. A failing proof remains a failed comparison even when the separate runtime audit matches.

## Mach-O relocations

```sh
./run reach bald bald-macho-types --release
macho=$(readlink -f target/reach/bald)
python3 -B audit/macho.py "$macho"
```

The [client](fixtures/reach/macho.rs) checks all 18 disk layouts and extracts 24-bit signed addends for 65,536 records with every tag byte and the four signed boundaries. The [audit](audit/macho.py) checks each backend's instruction sequence. It times separate calls and a loop in which the reader can inline. Both use the same wrapping checksum. A failed proof is reported separately from the runtime experiment.

## Supplemental test dependencies

When Rust needs a missing dev dependency to check a transformation in test mode, [the test adapter](src/test_scope/dev.rs) can check the package's own offline, locked Cargo graph. It matches the target, feature set, source and package release. Package and workspace locks are supported. Tests use a private Cargo target directory to protect the selected build's host macros. The normal library receives no new dependency. The plan records the evidence, including workspace and manifest hashes, metadata hashes, and any reuse of a normal transitive library in tests.

When the full set of supplemental imports matches libraries already generated from this capture, the translator can also supply their Rattle labels through Bazel's `test_deps`. See `test_graph.rattle_test_dependencies` in the plan. A shared workspace helper must have the same Cargo identity, source, edition, features, build settings and imports from the regular graph. A transitive import must match the recorded build inputs. A rename, a different feature set or an unavailable label leaves the supplemental Rust check separate. Rust metadata never becomes a Rattle library. The [fixture test](src/test_scope/dev.rs) checks that the helper appears only in the test list and runs the original test in Rattle.

A [separate test check](src/test_scope/dev/gated.rs) handles a narrowly defined upstream failure. An ordinary registry library has one regular dependency, no dev dependency or overlay, and an upstream test calls a function behind an unselected default feature. The adapter requires the same missing-function error before and after translation, including the test, definition and feature spans. It can additionally check the original package's locked graph if that one feature forwards to the same dependency and leaves unrelated selections unchanged. The normal library retains the original features. The plan records the selected test failure and stores the extra feature and test binding separately. A supplemental compiler check does not mark the selected tests as passed.

For a workspace test helper that passes a regular dependency's type across a crate boundary, the [shared metadata pass](src/test_scope/dev/shared.rs) checks that the source, package, features and target agree. It recompiles a simple library helper with the exact regular metadata already passed to the caller, including a staged overlay when applicable. Separate private dependencies come from the locked test graph. Complex host tools, custom build steps and unresolved type identities in such a helper can block the check. These steps establish Rust test compilation for the selected rewrites. Running an actual Rattle test still requires the corresponding test graph and verdict.

If a helper would use a smaller feature set for a shared library, the [workspace check](src/test_scope/dev/unified.rs) asks Cargo to reproduce the application's selection. When workspace unification widens unrelated inputs, the translator can request only the missing features of a direct dependency. Each requested feature must also appear in the workspace graph. The resulting graph must match the isolated graph except for the exact application features on the shared library and its own build script. All profiles, edges and other units must agree. The original and accepted graphs must compile in separate directories. A shared build script must reproduce the application's target configuration, environment and output files. The plan records the selection method, features and metadata hashes under `workspace_unification`. Only the supplemental test build uses these requests.

A package can run a build script for the host and again for the target. The [script check](src/test_scope/dev/unified/scripts.rs) matches the private Cargo output directories to the unit graph. It requires one target result and accounts for every host result separately. Changing target features can reorder the compiled scripts in Cargo's table. The checker accepts a permutation only when the complete units match unambiguously within the same package and every edge still selects the same script. The [tests](src/test_scope/dev/unified/tests.rs) cover distinct host features, reordered events, missing outputs, stale directives and changed dependencies.

The [feature selection check](src/test_scope/dev/unified/selection.rs) can also request missing features through one existing local test helper. The helper must directly depend on every changed library. Cargo checks the consumer and helper by full package ID. The only additional roots can be the existing helper and a single test unit identical to it in Cargo's unit graph. The checker predicts and compares every reindexed edge and both compiler events. A new dev dependency of the helper stops the translation.

## Native C declarations

The generated linker units still call the selected host functions. If an external provider cannot be translated, the [compiler adapter](compiler/bindings.rs) identifies the foreign items used directly by each consumer in its normal and test builds. The [binding pass](src/bindings.rs) generates only the required subset. For an ordinary Rust function the provider must also supply its implementation. It checks the proposed dependency separately for each consumer, repeats the check for the union and requires matching qualified Rust MIR and resolved items. No package name enables a substitution. An unhandled provider or consumer remains blocked.

The plan, coverage and probe reports distinguish `native declarations`, `partial bindings` with translated Rust bodies or packed field access, and libraries that passed MIR. Neither type of binding counts as a whole library. Read `foreign-bindings.json` in the generated package for the selected consumers, input digests, scalar declarations, defining modules, GNU symbol versions and data layout. The [ELF check](src/bindings/elf.rs) uses the host C compiler's `libc.so.6`. Names and versions alone cannot establish a correct calling convention or foreign contract. The [integration measurements](../../../clanker-docs/rattle-integration.md#calling-the-gnu-c-library) check specific signatures against C headers and run the original Cargo library, a Rust control with the generated declarations, and a separately marked unproved Rattle client.

The provider report records unsuccessful direct and forwarded requests separately in `direct_refusals` and `forwarded_refusals`. They can explain why a package lacks a declaration even when some other dependency also blocks translation. These diagnostics stay outside the manifest of accepted declarations.

A provider must have a checked library consumer that calls C. A collection of Rust constants, test calls or inactive dependencies cannot establish one. The [consumer checks](src/bindings/scalar_tests.rs) also cover three cases once a provider qualifies.

* A consumer using only integer constants or scalar aliases in both configurations records `scalars_only`.
* A library can use constants while its tests call C. The translator records `library_scalar_uses` and `additional_test_uses` and rechecks the combined declarations against both builds.
* A Cargo dependency can be inactive on the selected target. Both compiler runs must leave it unloaded. Each build must also pass with its metadata withheld and retain the same qualified Rust MIR. The manifest records `unloaded_with_metadata_withheld` and an empty list of uses. An explicit load or a test-only dependency cannot use this path.

The [Linux inventory](audit/linux_std.py) reports these cases separately. The checks apply to the observed target and feature set.

For indirect uses through a re-export, [the comparison](src/bindings/through.rs) checks the consumer with the original and the projected provider. If a test requires separate Cargo metadata, both compilers use the same locked inputs. They rebuild helpers that share a regular dependency against their respective graphs. The check records a digest of the test inputs alongside the resolved declarations and qualified MIR. A changed digest or a test-only provider substitution stops the replay.

If the caller of a variadic C function also forwards Rust methods, [the checker](src/resolve/bindings/variants.rs) replaces the C supplier while keeping the other generated dependencies. After the call edits it repeats concrete method selection and source location checks with the fixed imports in both builds. The [regression test](src/bindings/dispatch_tests.rs) passes the result of an overridden `Iterator::fold` to `snprintf`. Any use of the default iteration path panics.

A transitive dependency can retain the original variadic declaration while the immediate caller checks a fixed-arity view. The [two declaration models](src/resolve/bindings.rs) use distinct Rust metadata identities. Both still refer to the same C symbol. A value of a nominal type from one model cannot silently pass for a value of the other. [Regression tests](src/bindings/coexist.rs) exercise both outcomes.

A [shared C record](src/bindings/shared.rs) sometimes passes between two Rust libraries through a constructor or trait implementation. When isolated replacement fails, the translator can retry inside a validated application with the same record required on both sides. It checks package IDs, rebuilds all dependency paths to the declaration provider in topological order and compares the original resolved Rust bodies. It repeats the check for the final combined declarations. A specialized call also needs both signature models of the [generated dependencies](src/resolve/bindings/shared.rs). The translator verifies the package hashes and checks the caller's library and test builds. When a test descriptor contains its source path, it repeats the comparison with a stable path before publishing the digest. Both passes use the staged dependencies, including the generated traits for method dispatch. [Tests](src/bindings/shared/tests.rs) cover changed sources, an extra dependency, missing evidence and a shared record returned through a trait. The checker keeps a single nominal identity for each shared type and rejects dependencies it cannot rebuild.

Run `python3 -B audit/output_lease.py target/reach/.runs/<run-id>` on the complete Bald release survey. The [file lease audit](audit/output_lease.py) requires a GNU/Linux host with `strace`, `/proc` and file leases on `/dev/shm`. It checks the six selected Cargo libraries, the exact target features, host dependencies and build script output. It verifies the generated `fcntl` declarations for the descriptor query, integer flag and record pointer, reconstructs the three edits to the call sites and validates the thread-local error helper. A verified subset of a partial C provider stays separate from whole libraries in the survey.

The [client](fixtures/reach/output_lease.rs) runs in both Rust and unproved Rattle. A separate [controller](audit/lease_trace.py) makes a hard link, opens a conflicting writer and checks that an independent lease survives. It tests a writable descriptor and a writable mapping held after the last writable descriptor closes. The traces must match the watcher thread IDs, signal masks, signal descriptors, read leases, polling results and final queries. The last writer may race with destruction of the unfinished lease.

The [raw pointer pass](src/byte_steps.rs) expands a resolved call to `wrapping_byte_add`, `wrapping_byte_sub` or `wrapping_byte_offset` into a byte-pointer cast, the matching wrapping step and a cast back. It requires a sized pointee, no receiver adjustment and the original raw pointer type and mutability after inference. The [compiler](compiler/byte_steps.rs) identifies all three inherent operations. A primitive cast such as `(p as *mut u8)` preserves the indices of user types on enclosing structure updates. Writing the equivalent generic `p.cast::<u8>()` shifted those indices in the page policy and its inlined copies, which failed the comparison. The comparison uses typed, inlined MIR after rustc removes storage markers. It compares the argument count, all local types, control-flow edges and instructions. The operation can produce an out-of-bounds address. It grants no permission to read or write there.

Run `python3 -B audit/arena_pages.py target/reach/.runs/<run-id>` to exercise the complete generated memory library. This [audit](audit/arena_pages.py) reuses the [ownership client](audit/reservation.rs) with the full library in place of the isolated module. It checks the GNU mapping declarations against C headers and traces every split, release and rollback at all 512 page-aligned offsets in 2 MiB. The [page client](fixtures/reach/arena_pages.rs) tests the initial region, both aligned suffixes, an unaligned start and an inaccessible mapping. The audit checks the requested addresses, lengths, hint flags, failure results and data preservation. Both clients need a clean GNU/Linux environment with 4 KiB pages and `strace` fault injection.

Run `python3 -B audit/memory_policy.py target/reach/.runs/<run-id>` to check the huge-page policy client from the same survey. The [binding audit](audit/memory_policy.py) checks the complete selected graph, including the private Rayon fork, as well as all three signatures of the variadic `prctl` calls. The [reference](audit/native_release.py) links the matching release libraries. The Rattle client uses the generated modules without a proof verdict.

The [trace check](audit/policy_trace.py) runs each version in short-lived child processes on Linux. It compares the exact order, arguments and results of nested transparent huge-page policy changes. `strace` injects `EINVAL` for reads and `EPERM` for writes at each position on the normal path. A separate case at each read returns mode 3, which preserves the exception for explicitly advised mappings. The audit checks who restores the previous policy after each failure.

The [export check](compiler/binding_exports.rs) inspects public names in each module, including items never read in a function body. Each named import must map to a supported declaration in that consumer's own build. A fixed C function must already have a checked use. If one import brings both a type and a value into scope, the check records both. The binding manifest records each module, public name, kind and original declaration under `consumers.<package>.exports` separately for library and tests. [Tests](src/bindings/exports.rs) change unused constants, record fields and type aliases. Glob exports and `pub extern crate` remain unsupported.

Only a checked application can re-export the dependency root through a single public import. The [downstream check](src/bindings/through.rs) records the exposed names in `provider_modules`. It recompiles emitted users of the module, including re-exports through other libraries, against a second Rust dependency graph containing the generated provider. It checks the resolved declarations and qualified MIR of each library and test build. A missing use rejects that consumer and its dependents. An indirect user that needs its own variadic, packed or private function pointer edits still needs a direct edge. The re-export does not offer the full supplier API to callers outside this application.

A [downstream caller](src/bindings/forwarded.rs) can add fixed C imports, type aliases and constants used solely through a checked chain of re-exports. The compiler examines both configurations, including test-only calls. The generator records the path and both comparisons in `forwarded_consumers` only after rebuilding against the combined interface. It reports discarded candidates in `forwarded_refusals`. New record layouts, function addresses, inline bodies and calls requiring their own binding edits need direct evidence. A fixed C call that returns `!` keeps its diverging signature. A variadic function or stored function pointer returning `!` remains unsupported.

The [body extractor](compiler/binding_inline.rs) reads public, non-generic, safe `const fn` definitions after macro expansion. It preserves the Rust or non-unwinding C ABI and the inlining hint. Its expression language contains only primitive integer and Boolean operations on parameters and literals. The [generator](src/bindings/declarations/inline.rs) checks the expression again and emits a Rust-dialect function in the original module. Both the runtime and constant-evaluation MIR of the regenerated Rust must match what the consumer resolved, as must the caller. A missing or ambiguous body blocks the consumer. These are compiler checks on the Rust projection. The Rattle executable needs its own checks.

A [runtime wrapper](compiler/binding_direct.rs) can also return the result of one public, fixed-signature C import in the same provider. The wrapper must be a public, safe, non-generic function with integer arguments and an integer result. The extractor checks the expanded source and the complete Rust MIR. It requires a direct call, every argument exactly once in order, the same integer types and an unchanged return value. The generated wrapper keeps the ABI and inlining hint. The consumer must resolve the same call and the linker must supply the actual symbol. Extra work, symbol aliases, private imports and function pointers remain unsupported here.

The [signal test](src/bindings/inline_tests.rs) compares both real-time signal bounds against Rust using the locked library. It checks that the linked Rattle client imports both glibc functions, since the runtime decides the bounds.

The [array extractor](compiler/binding_arrays.rs) handles straight-line functions that index the sole integer array of a checked C record. It retains the original raw pointer or late-bound reference, mutability, safety, calling convention and indexing expressions. It accepts local scalars and tuple bindings, primitive operations, and the actual core `size_of_val` and slice `fill`. The [source check](src/bindings/declarations/arrays.rs) rejects additional names or operations before compilation. A private copy of the two MIR bodies uses a common type identity only for the independently matched record argument and its debug size and alignment operands. The checks, offsets, bounds, calls and branches must still match. The Rust comparison crate must retain any debug pointer assertions that require panic support.

Supported inputs include machine integers up to 64 bits, simple aliases, chains of raw pointers to integers or `c_void`, and named `repr(C)` records passed or returned behind raw pointers. The [record generator](src/bindings/declarations/records.rs) keeps the mutability of each pointer and the defining module of each record. Each record must be `Copy` with a built-in `Clone` derive. Its fields may be integers, raw pointers to integers or `c_void`, fixed arrays of integers, or other eligible records from the same provider. The check recurses through each nested record. Fields may be public or private to the defining module.

A raw pointer may also name an [opaque marker](compiler/binding_records.rs). The compiler must resolve a nongeneric, zero-sized `repr(C)` struct with `Copy`, derived `Clone`, alignment one and two private fields at offset zero. The first is `()` and the second must be core's `PhantomData<(*mut u8, PhantomPinned)>`. The adapter checks the definitions and rejects explicit implementations of `Send`, `Sync` or `Unpin`. The [declaration](src/bindings/declarations/records.rs) keeps both fields private. Its report records the Rust marker layout separately. The C object has unknown size and alignment. Embedding it by value or using a reference as storage in a variadic tail is unsupported.

For private fields the [compiler adapter](compiler/binding_records.rs) also recognizes a crate-visible transparent tuple struct with a single private `MaybeUninit<T>` field. Its only type parameter must have just the usual `Sized` and `Copy` bounds. The check requires the actual core type, the built-in `Clone` derive and layout equality with an integer or fixed integer array. The projection keeps the wrapper's name, module and visibility. It records each such field under `maybe_uninit_fields` and leaves the slot uninitialized unless the original operation writes it. Array lengths can use constants that rustc evaluates for the concrete field type.

The [record trait check](compiler/binding_traits.rs) identifies the compiler's own `Debug`, `PartialEq`, `Eq` and `Hash` derives. Selected handwritten methods can ignore private padding, print the wrapper type name, compare a sequence of fields or hash borrowed fields or local copies. Each method with a body must reproduce the supplier's typed runtime MIR fingerprint in the Rust projection. The check retains field order and never adds a skipped field. The generated dialect uses integer loads for unaligned reads. Where Rattle lacks traits on C function pointers, [the generator](src/bindings/declarations/traits.rs) uses code addresses only in the corresponding derived operations. It preserves an optional pointer's presence and exact signature. The Rust control keeps the original derives. These adaptations have [runtime tests](src/bindings/trait_tests.rs) and are outside the MIR identity claim.

A zero-length integer array contributes its alignment even when it adds no bytes. The enclosing record must have nonzero size. The generator preserves `#[non_exhaustive]`. When a record and a fixed foreign function have the same name, both keep that spelling. The report gives the record a `type::` prefix to disambiguate the keys.

A [private function constant](compiler/binding_callees.rs) may select a fixed C function at compile time. The initializer must be the foreign item itself, with exactly the declared function-pointer type. Every use must call it directly. Copying or returning the pointer or inspecting its address blocks the projection, since the address of an imported function can differ across the ABI. The generated client retains its constant. The `private_calls` entries record the symbol and call count for library and test builds.

The generator recomputes each offset, size and alignment, including array alignment and nested tail padding. It checks these values against rustc and emits constant assertions in the generated modules. Passing whole records by value, explicit alignment, pointer arrays, other restricted visibility and unknown field types stop the rule.

Fixed C parameters and unpacked fields may contain non-unwinding `extern "C"` function pointers. The signature keeps safety, argument and result types, and the distinction between a required callback and `core::option::Option`. Only machine integers, raw pointers to integers or `c_void`, and unit results are supported within these signatures. The generated code asserts size and alignment. The [callback test](src/bindings/callbacks.rs) checks invocation from C and a nullable field. Ownership, lifetime and re-entrancy remain obligations of the caller and the library.

The [packed record pass](src/bindings/packed.rs) accepts `repr(C, packed)` records with one-byte packing and primitive integer fields. Rust checks the caller against the original packed record first. The generated provider and its consumers then share a checked layout inventory in `packed.json`. The [field pass](src/packed/edit.rs) uses alignment-one byte arrays and native-endian conversions. The field types change, so this is a partial binding. Embedding these records in other records or passing them by value across C is unsupported.

Variadic replay checks the generated storage, its conversions, and the surrounding caller in the original and fixed-signature models. The compiler rejects a user-supplied type of the same shape during initial discovery. The [Linux test](src/bindings/packed_tests.rs) exercises both passes in [one client](fixtures/reach/packed_events.rs) and checks that unrelated consumers keep ordinary bindings.

The [generated proofs](src/bindings/Sentinels.antt.in) cover the casts for null and all-ones pointer constants. The pass refuses addresses of allocations, other nonzero addresses, extra native libraries, supplier hooks, unresolved symbol aliases and changes to direct calls. If a consumer has multiple unsupported entries in one inventory, its diagnostic lists all distinct entries.

A fixed C callback parameter may receive raw pointers to [checked records](compiler/binding_records.rs) from the same provider. The compiler checks the full types behind pointer fields, including each level of mutability. The [layout pass](src/bindings/declarations/records.rs) requires a complete, acyclic set of target records and checks each field offset. It rejects unknown targets and embedded packed records. Passing a record by value needs its own ABI analysis.

The [callback client](fixtures/reach/callback_records.rs) uses glibc's `dl_iterate_phdr`. The [test](src/bindings/callbacks.rs) compares both generated layouts and all 16 fields to expectations checked against the [C headers](fixtures/reach/loader_layout.c). It passes a context pointer, checks early termination at the first object, then reads every object's ELF program headers. These are runtime and layout checks. They assume glibc's callback lifetime and loader guarantees.

The [stream test](src/bindings/opaque.rs) compares the [header signatures](fixtures/reach/opaque_streams.c) and exercises two [fully buffered files](fixtures/reach/opaque_streams.rs) with glibc. It checks the sizes before flushing, after flushing just one stream and after passing a null pointer to flush all streams. It reads the bytes back, including zero and 255. The negative clients require both compilers to reject access to a private field and bounds on `Send`, `Sync` and `Unpin`. These executables are unproved.

The [record test](src/bindings/records.rs) uses the locked `libc` source and Cargo configuration. It checks the layout of `utsname` (six arrays of 65 signed bytes) and `iovec` (one pointer and a length). The [client](fixtures/reach/system_records.rs) calls `uname`, `readv`, `writev` and `pwritev`. The harness checks the original and unproved translated builds twice each against the same expected bytes. It covers invalid file descriptors, a short read across buffers, NUL and non-UTF-8 bytes, an offset write followed by a sequential write, and EOF.

```sh
cargo test --locked bindings::records:: bindings::opaque:: bindings::packed_tests:: bindings::references:: bindings::record_refs:: bindings::scalar_tests:: bindings::callbacks:: bindings::words:: bindings::accessors:: -- --include-ignored --test-threads=1
```

For C varargs the [Rattle FFI guide](https://github.com/anthropics/rattle/blob/3237c1496/rattle/compiler/backend/abi/ffi/README.md#c) prescribes a fixed import per promoted argument list. The first distinct list in sorted order keeps the original symbol name. [Further imports](src/bindings/declarations/catalog.rs) use `#[link_name]` for that symbol. The `src/lib.rt` root explicitly selects Rust dialect. Only `rust/lib.rs` with the real ellipsis and re-exports may be linked by Rust.

For each additional signature, [the caller pass](src/bindings/variants.rs) uses rustc’s resolved callee, promoted types and exact source span. It can change a direct path and remove a private import that the change made unused. It first checks the rewritten caller with a re-export of the **variadic** declaration. That comparison requires identical qualified MIR. A second metadata check uses the **fixed** signatures. Only the corresponding direct callee paths may differ. The compiler must report the same underlying C symbol, argument types, operands and control flow. Both checks cover library and test builds. The plan pins the generated provider and caller labels. Each rewritten caller has a `foreign-calls.json` file with source digests and the exact sites.

A macro may pass through a call in a conditional item. For each changed callee, argument conversion and explicit reborrow, the [compiler check](compiler/binding_expansion.rs) requires one direct call operand at the exact source span. It temporarily replaces each operand in a copy of the expanded syntax tree with a distinct marker, then compares the entire printed expansion. A duplicate use, an altered stringification or an edit outside the checked operands fails the comparison. Private control files are read under the original source paths, so path-dependent values and the test harness keep their source locations. The typed call checks run independently in both configurations.

A pointer to a checked integer record can appear in a fixed or promoted argument list. A shared reference to an immutable static atomic integer can be passed directly in a variadic slot with the exact resolved type and no adjustments. The [scratch control](src/resolve/bindings/control.rs) reproduces the fixed signature's implicit reborrow and compares it with the real variadic call. The published caller keeps the original argument. When constant storage numbers change, [allocation comparison](src/mir_labels.rs) requires a consistent one-to-one match, retaining all allocation data and pinning labels that cannot be identified.

For a shared borrow of a named integer constant in the caller's crate, the [compiler](compiler/bindings.rs) evaluates the original type and bits. The published call still passes the address of the constant. The private control reproduces the implicit reborrow, including any promoted allocation. The report separates these uses under `constant_reborrows` and stores the bits as a decimal string so that wide values survive JSON readers. Mutable borrows of constants, associated constants, macro-generated definitions and arrays of constants are excluded.

A direct borrow of a local record from a separate dependency can cross a variadic call even if the C provider cannot name the record. The [operand pass](compiler/binding_words.rs) requires a public, nongeneric `Copy` struct with C layout and public integer fields. It rejects padding, packing and explicit alignment. The [caller](src/resolve/bindings/words/record.rs) checks size, alignment and each offset at compile time. It borrows the local once, casts to a raw pointer of the same type and mutability, then to the corresponding pointer to `c_void`. The compiler rechecks both casts and the exact reborrow. A separate Rust control checks the original choice of local in both builds. Only the pointer crosses the boundary. Whether the foreign command may read or write the record, and for how long, remains the caller's responsibility.

A local binding can carry a shared or exclusive reference to an integer, a nonempty fixed integer array or a checked record. The pass accepts the binding itself or a direct borrow of it. It checks the reference type and mutability separately for library and test code. Only the private control adds the reborrow. `foreign-calls.json` separates `local_reborrows` and `static_reborrows`. Temporaries, captures, projections and implicit adjustments are unsupported. The [Linux test](src/bindings/references.rs) checks real locks, an integer query and binary I/O for both forms.

A separate [compiler check](compiler/binding_words.rs) covers variadic operands whose original type cannot appear in the generated import. For a local core `NonZero` it uses `get`. For a local, single-field `repr(transparent)` chain it requires `Copy`, no drop, equal layout and ABI at every layer, and a final 32-bit, 64-bit or pointer-width integer. Only then can a bit-preserving conversion expose the integer. No user-defined method is invoked. A raw pointer to a transparent wrapper over a checked provider record can instead change its pointee type. The original pointer expression stays intact.

The [caller check](src/resolve/bindings/words.rs) re-resolves every inserted operation and compares the complete variadic caller with independent Rust controls for library and tests. The fixed-signature comparison follows that step. `foreign-calls.json` lists these initial edits under `argument_conversions`. Its callee locations refer to the code after those conversions. The [test](src/bindings/words.rs) includes a deliberate swap of two same-typed arguments.

The [private union check](compiler/binding_views.rs) recognizes an unsafe integer getter and its private helper in the provider's typed MIR. The helper takes a shared reference to a field within a C layout at the address of the receiver. Only a single member that fills the whole union with the same alignment can supply the integer. The [generator](src/bindings/declarations/views.rs) uses `MaybeUninit` for that member, retains the other types with zero-sized `PhantomData` fields, and checks the size, alignment and field offsets. The getter reads only the requested integer. Both compiler inventories must describe the same private layouts, helper, selected member and field. A branch, extra call or second read prevents this projection.

The [client](fixtures/reach/union_views.rs) runs in an isolated process. It checks Linux `waitid` on a real child and then varies the child PID and exit status independently of the intervening UID. The source and generated clients use the same public methods. The [tests](src/bindings/accessors.rs) reject a changed field of the same type and an altered helper body. This support is limited to private storage in a checked binding provider. It does not implement general Rust unions in Rattle.

The following tests use the captured GNU x86-64 release units. The API test also needs `qemu-x86_64` on `PATH`. It exercises the normal and upstream forced file-fallback configurations in separate builds, checking the latter's Rust expansion before the Rattle run. The ABI test needs `strace`. Both check strict diagnostics before building their separate unproved clients. See the [results and limits](../../../clanker-docs/rattle-integration.md#gnu-system-calls-and-opaque-pointers).

```sh
./run probe getrandom@0.4.3 --release
entropy=$(realpath target/selection)
python3 -B audit/gnu_words.py "$entropy"
python3 -B audit/getrandom_release.py "$entropy"
```

Calls to imported functions must be direct, including calls through the checked private constants above. Publishing the address of an imported function could expose an adapter. A callback supplied by the caller has its own resolved function type. The pass refuses conflicting declarations, floating arguments, unpromoted small integers and sites requiring a change inside a macro. These checks cannot establish that an unsafe caller obeys the format string or flag-dependent rules of the foreign function.

A package's tests may select a different locked version of the same registry dependency. Only in that comparison, the [callee check](src/resolve/bindings/moved.rs) permits a change in the internal defining module of an otherwise identical, directly called foreign function. Each call must keep its result, arguments, return block and unwind edge. The test record lists both package IDs, source digests, feature sets and `direct_call_moves`. The two locked releases are compared before any generated import substitutes for the original.

[OS errors](src/errno.rs) use the calling thread's GNU `__errno_location`. A Rust re-export of the actual `std::io::Error` checks name resolution and complete MIR in both configurations. The [runtime implementation](src/errno/lib.rs) reads the code before constructing the error. That read requires a separate foreign contract. A concrete `DerefMut` returning a mutable slice can also use Rust's implicit reborrow at a return position with a declared slice type. This rule requires the same trait call in the Rust MIR.

```sh
cargo test --locked bindings:: -- --include-ignored --test-threads=1
./run probe bald-byte-search --release
python3 -B audit/platform_search.py "$(readlink -f target/selection)" "$ELF"
./run probe bald-running-build-id --release
python3 -B audit/platform_id.py "$(readlink -f target/selection)"
./run probe bald-lto-abi --release
python3 -B audit/platform_message.py "$(readlink -f target/selection)"
./run probe memmap2 --release
python3 -B audit/memmap.py "$(readlink -f target/selection)"
python3 -B audit/reservation.py
python3 -B audit/alias_mapping.py
```

Set `ELF` to an unstripped Bald executable for the symbol-length sample. The reservation comparison stages the complete production reservation module, its enclosing configuration and its arena alignment constant in isolation. The [file alias comparison](../../../clanker-docs/rattle-integration.md#fixed-address-file-aliases) combines the complete `memmap2` library, the original binary-object `mapping.rs`, that owner, the cached page-size function and a pinned selection of `nix`. It checks both forms of `mremap` in one executable. The Rust baselines link the original `bald-memory-advice` release library. The C and syscall checks require x86-64 GNU/Linux, 4 KiB pages, `cc`, binutils and `strace` with fault injection. The memory-mapping comparison also needs permission to lock four pages, and exercises the Linux split-mapping `EFAULT` path. Keep `LD_PRELOAD` and `LD_AUDIT` unset. The formatter audit uses a counting library only in separate untimed processes.

## Native worker arenas

Run `python3 -B audit/arenas.py` on x86-64 Linux with strace. The Rattle client owns an opaque pool through a small Rust adapter. The Cargo host uses Bald's private Rayon fork and page reservation code. Each broadcast fills one aligned arena per worker, then hands ownership of the reservations back to the host. Immutable slices borrow that owner. Filling again requires exclusive access. Dropping the owner releases the final batch. The four imported operations are trusted. This tests a mixed implementation, including the actual mapping and worker paths. It does not translate Rayon or install a global allocator.

## Build scripts

Use generation, probe, build, test and compare only on trusted Cargo projects. If the graph has library build scripts, these commands run a locked Cargo check, including normal build scripts and proc macros, with the selected packages, target, feature switches and profile. For library tests the check includes test targets. A cold workspace check can take several minutes and requires the same native tools as a Bald check, including LLVM and Clang. In this environment use `source /workspace/tooling/bald-env.sh` and `unset XDG_CACHE_HOME` before the workspace probe to keep Bazel’s usual cache.

The adapter consumes target build-script messages and requires one successful target library artifact for the same package ID, source path and test mode. It compares features, optimization level, debug assertions and overflow checks against the selected Cargo unit. A successful normal build cannot supply evidence for a failed test harness. The pinned Cargo's target directory layout distinguishes host artifacts and identifies cached directive logs. A failed check can still supply successful independent units. Missing or conflicting results block the affected package. Arbitrary native link paths, linker arguments, absolute environment paths and unrecognized rustc directives are blocked. A Cargo links key alone does not imply native code.

The [static archive reader](src/script/archive.rs) accepts a single `static=NAME` under `OUT_DIR` and one matching `native=` search directory. It checks the actual directive log, rejects symlinks and path traversal, validates the member index against the x86-64 ELF definitions and retains the archive verbatim. Only strong function definitions can satisfy a Rust import. The inventory distinguishes unbound functions, global data, hidden code labels, undefined names and optional weak references. The translator's own small native bridges still require their exact sets of exports.

The [Rust observer](compiler/imports.rs) reads the active C declarations in both library and test builds before and after translation. The [binding pass](src/script/archive/source.rs) adds explicit `unsafe` on legacy C blocks containing active declarations, including blocks in separate modules. For selected adjacent binding includes it checks compiler reads, expansion and MIR in both configurations. The [type comparison](src/script/archive/dwarf.rs) uses the defining archive member's relocated C debug information. It checks argument counts, integer widths and signs, pointer qualifiers, callback signatures, named opaque pointees, record fields, sizes and offsets, explicit alignment where available, and unsigned 32-bit enums. A raw Rust `u32` result can represent a C enum of that width. The record lists the original enumerators. An exact, integer-only archive without debug information still uses the original Rust-only signature check. Extended archives require C type information for every imported function. Variadics, renamed imports, unsupported type encodings and ambiguous definitions stop the pass.

A C `_Bool` must be one byte and match Rust `bool`. A pointer to an uninhabited Rust enum needs a matching typedef on that pointer's C struct type. A direct argument of an unsafe foreign function may use a local `i32` alias for a named unsigned 32-bit C enum. The alias and typedef names must match, each typed Rust constant must match a named C enumerator, and the C values must fit both representations. The x86-64 System V argument slot carries the same bits. The inventory records the full domain and flags the caller's obligation to choose a valid value. Untyped integers, safe declarations and callbacks get no such exception.

For a single Cargo object with startup or shutdown functions, the [ELF check](src/script/archive/lifecycle.rs) requires ordinary `.init_array` or `.fini_array` entries with checked relocations to local functions. The [retention pass](src/script/archive/retention.rs) needs a private `#[used]` static initialized to a strong C import. It checks the resolved expression and the evaluated function pointer, rejects other uses, and preserves an eight-byte retained pointer in `retained.s`. Bazel checks this file's digest and includes the slot even under section garbage collection. The original archive supplies the constructor and destructor bodies. Weak definitions and hidden thread-local objects are inventoried separately. Neither can supply a callable import. This rule does not translate Rust-defined startup functions.

Bazel checks both `native.a` and its `native.json` inventory before exposing the objects through `cc_import`. The comparison depends on the producer of the debug information. It cannot establish a foreign function's behavior, the validity of its inputs and outputs, optional callback semantics or a proof of Rattle's machine ABI. Ordinary comparisons stop at this boundary. The translator grants no foreign assumptions. The [reviewed test](src/script/archive/tests.rs) names one import independently and checks the emitted assumption list.

To [compare compression callers](../../../clanker-docs/rattle-integration.md#native-compression-archives), run the following from this directory with GNU/Linux x86-64, `cc`, the C development tools, Python's `zlib` and the system `libzstd.so.1`. Use the report directories printed by the two probes in order.

```sh
./run probe libdeflater@1.27.1 --release
./run probe zstd-sys@2.1.0+zstd.1.5.7 --release
python3 -B audit/native_compression.py LIBDEFLATER_REPORT ZSTD_SYS_REPORT
```

For the safe wrapper, also cache the crate's own test lock. Set `ZSTD_SAFE` to the `zstd-safe-8.0.0` directory Cargo unpacked for this checkout. The separate test run builds the upstream provider from that lock in private directories. It expects the selected failure and checks the complete test list twice on each tree with the supplemental feature.

```sh
cargo fetch --locked --target x86_64-unknown-linux-gnu --manifest-path "$ZSTD_SAFE/Cargo.toml"
./run probe zstd-safe@8.0.0 --release
python3 -B audit/zstd_tests.py ZSTD_SAFE_REPORT
python3 -B audit/bald_compression.py LIBDEFLATER_REPORT ZSTD_SAFE_REPORT
```

The [Bald client](audit/bald_compression.py) uses the selected release libraries, without the extra test feature. It extracts three complete functions and checks the compressed frames with separate system decoders.

The client is unproved. The [audit](audit/native_compression.py) builds both Rust configurations against precisely the native archives passed to Rattle. It checks the source trees, archive inventories, features and dependency edges, runs all three binaries twice and checks the complete transcript and independently decoded data.

* The Rust reference receives feature and script cfgs, debug assertions, overflow checks, supported environment entries and OUT_DIR. The matching package ID and library target in Cargo metadata supply CARGO_PKG_NAME, CARGO_PKG_VERSION, CARGO_CRATE_NAME and CARGO_MANIFEST_DIR. This includes external packages when dependency metadata is available. The adapter parses literal names in `env!` and `option_env!`, including nested calls and escaped strings. It declines computed names and unknown keys anywhere in a compiler input, including disabled branches. For an otherwise blocked file, rustc records module lookup, text and binary file reads in library and test configurations. A file absent in both inventories may be omitted from the private package. Both inventories must still match after omission. The report records its path and hash. No value from the translator process is substituted for the missing key. This is a conservative token check. Macro aliases and calls introduced by external expansions can escape it. A manifest directory makes the generated package specific to this checkout. Rattle receives script environment entries through Bazel and the probe CLI. The plan records environment keys. Values are present in the generated BUILD file, so keep generated packages private.
* In explicit cfg attributes, cfg_attr predicates and cfg! calls, enabled build-script flags and matching string values become `all()`. The same pass imports enabled target features from `rustc --target x86_64-unknown-linux-gnu --print cfg` even for libraries without scripts. This keeps the default SSE2 path selected. Before generation, the translator compares Cargo’s effective `--print=cfg` to the default target under identical bootstrap settings. It rejects differences such as AVX2 enabled by target configuration, RUSTFLAGS or CARGO_ENCODED_RUSTFLAGS. It queries stable rustc separately for the emitted features. Flags that only change machine code or tuning without changing cfg are outside this check. Other predicates remain in place. The pass does not expand arbitrary macros that construct predicates. Only calls resolved by rustc to the core cfg macro are eligible. Other calls stay unchanged. For those calls, a temporary invalid predicate must leave expansion unchanged, which lets inactive code pass. A [macro pass](src/script/templates.rs) handles fixed target-feature predicates on repeated whole items and attributes in expression templates. A Boolean literal parameter can supply a separate predicate. Simple repeated identifier arguments and type fragments outside the attributes can be checked without expanding or changing the repetitions in the emitted source. Dynamic feature names and opaque macro arguments are refused. For each changed macro definition the adapter checks the entire original and expected token trees in expanded Rust. The rest of the expansion must match byte for byte, and macro edits also require identical printed Rust MIR. These checks are specific to the selected configuration. Pretty-printed expansion cannot establish hygiene or equivalence in other configurations.
* Item-level `include!` and expression-level `include_str!` accept `concat!(env!("OUT_DIR"), "/...")` with literal suffixes. [Per-call checks](src/script/generated.rs) give every use a distinct temporary input, even for repeated reads of the same file. Rustc has to read the expected paths. The pass compares expanded tokens, including literal contents, and resolved Rust MIR in the library and test configurations. It embeds UTF-8 contents and records digests and locations.
* A private `macro_rules!` with one empty matcher can include generated items directly in its transcriber. In that case the generated source may contain inline modules, imports, type aliases and constants. Nested includes, binary inputs, dynamic paths, exported templates and unconfirmed reads stop translation.
* Rattle needs module names before macro expansion. For a [private module macro](src/script/preload.rs) imported with `#[macro_use]`, the translator can pass the declared file module names as identifiers at the root call. Rustc has to confirm the definition, call, active paths, expanded tokens and MIR. The pass leaves the original declarations, attributes and files in place.
* For direct, literal `include_bytes!` and for literal `include_str!` outside the staged source, the [resource pass](src/resources.rs) checks that rustc reads the input and still produces the same expansion after relocating each individual occurrence. It compares each relevant configuration and refuses symlinks, paths escaping the workspace (the package for external crates) and ambiguous or unread inputs. Text is staged beside the module under a private name. A doc attribute can keep its original width with spaces. Other edits go through the source location checks. Binary data becomes the exact escaped Rust byte literal at compile time. The report records the original input and its SHA-256. No runtime file I/O is involved.

The [configuration pass](src/script/select.rs) resolves `crate::cfg_select!` at the crate root using rustc in both library and test modes. It leaves an agreed local macro intact, follows a re-export of the standard macro and refuses differing definitions. A selected standard expression still has to reproduce both the expansion and Rust MIR.

For edits that move embedded inputs in a crate using `#[track_caller]`, the [location check](src/script/locations.rs) compares compiler observations of tracked calls in both modes. Only the source tree prefix may change. An altered call location, changed tracked declaration, explicit access to the caller location or missing compiler evidence stops this rewrite.

For [method forwarding](src/forward.rs), the compiler records successful file lookups and reads during the same runs that resolve calls and collect concrete implementations. The check compares those inventories before and after the edit for the library and its tests. If a file is identical to the original and absent from all those inventories, `unread_location_files` records that the location scan skipped it. This covers platform modules outside the selected build. An active `include_bytes!` still counts as a read. If a required development dependency is missing, no file gets this exception. [Regression tests](src/forward/tests.rs) exercise test-only reads, changed files, missing input evidence and tracked calls.

The [table pass](src/resources/tables.rs) also handles explicitly located literal tables and simple constant aliases, including casts. It checks the source and resolved include, then compares expansion and Rust MIR in both modes. Conditional root includes must agree in library and test builds. Inactive directives are blanked in place. When tests use source text as data, the [resource pass](src/resources.rs) retains the original bytes separately so the test input is unchanged. A shadowed include macro or unaccounted input prevents publication.

## Verification of a translated library

```sh
./run probe bald-global-name
./run build bald-global-name --contracts=audit/name_ptr
python3 -B audit/name_ptr.py
```

Use `--contracts=DIR` once per annotated package with generation, probing, building, testing or comparison. The [bundle](audit/name_ptr) is supplied by the application author. The [loader](src/contracts.rs) requires both the original and translated `lib.rs` digests, exact signatures and unique active rustc definitions. It inserts ghost imports, clauses and optional totality markers while retaining each function body. Only unsafe functions can receive preconditions or ghost arguments. Review the specs and proofs as trusted build inputs. The generated tree digest covers them. Run the audit immediately after the build, or pass `--run target/.runs/run-…` to select its recorded output.

An unannotated probe demonstrates lowering only. The constructor proof establishes the exact length, address, valid slice parts and shared bytes for the lifetime of the input. The [safe client](audit/name_ptr_client/roundtrip.rt) uses those facts to discharge the unsafe getter's obligations and prove that the round trip returns the original bytes. The [audit](audit/name_ptr.py) checks the source digests, compares optimized code and execution, and makes four deliberate changes that must fail in the constructor, getter or caller proof. See [the audit report](../../../clanker-docs/rattle-audit.md) for the precise guarantees and limitations.

## Application reachability

Run these commands from the translator directory in Bald's native build environment. Each reach run can take tens of minutes and uses several GiB of temporary storage. The final command attempts the complete application, including blocked units.

```sh
./run reach bald crossbeam_utils crossbeam_epoch --release
./run reach bald bald-coff-types --release
python3 -B audit/records.py "$(realpath target/reach/bald)"
./run reach bald --release
```

The first argument names a Cargo package and its same-named binary. Subsequent names select components in that binary's ordinary graph. Selecting an internal library includes the workspace part of its dependency closure. Removal of unused declarations is confined to external dependencies. The closed application can also narrow eligible checked const parameters in workspace libraries. Omitting subsequent names selects the whole binary. Use a successful run's specific report directory for comparisons, as each new invocation updates the discovery symlink. A completed reduction and a successful Rattle build are separate results. Keep the generated subset private to the captured application, target and features.

The [private comparison builds](src/reach/manifest.rs) pass the same `SOURCE_DATE_EPOCH` to Cargo, including the layout recheck. They retain the caller's timestamp when set and otherwise use the Unix epoch. Look for `source_date_epoch` in the reachability report. This makes C `__DATE__` and `__TIME__` values reproducible in tools that honor the standard. It can change the build date displayed by a native dependency relative to a wall-clock build. The comparison still requires identical bytes, including every imported build output. A changed manifest reports the first differing field. The translator leaves the parent environment and ordinary Cargo builds alone.

The pinned [rustc wrapper](compiler/reach.rs) captures expression paths, resolved methods, generic arguments and the concrete items selected by the compiler's monomorphization collector. It requests MIR metadata from the target dependencies so the collector can see generic code across crate boundaries. It publishes each trace after flushing it. Both captures must contain exactly the target libraries and binaries in the corresponding Cargo check unit graph. Duplicate crate names and unsupported target kinds stop the run. The report records the expected package IDs, profiles, features, target kinds and source paths. Host tools and build scripts are outside this inventory. These are compiler observations before final linking. Library code can be collected even when the executable would discard it. Type-only requirements may never appear as calls.

The [panic inventory](src/reach/unwind.rs) in `report.json` lists `panic_handling.units` across the whole Rust application. The compiler identifies standard `catch_unwind` and `resume_unwind` references, including renamed imports. Each entry gives the selected status, Cargo panic strategy and retained reference sites. The report counts references removed by the checked reduction separately. Stock Rattle aborts on panic. A retained reference in an unwinding Rust build deserves review even when the translation passes MIR. The count includes function pointers and generic bodies that may never run. Zero references cannot establish equivalent cleanup, thread or panic behavior.

Rust gives `catch_unwind` and a thread join the same error type. Rattle spells the latter as `Infallible`. For a local enum combining the two results, the [compiler adapter](compiler/join_payload.rs) looks for a direct capture and a two-arm match that forwards either the stored result or a standard join. The [conversion](src/abort_joins/mixed.rs) spells out the boxed payload in the field and return type and rechecks the Rust MIR. It then applies the [payload conversion](src/abort_joins/payload.rs) to the join error. The Rust implementation returns the same box. The Rattle implementation eliminates the uninhabited error. A panicking Rattle worker still aborts the process.

The [reducer](src/reach.rs) proposes whole generic impl methods containing a union, method-only trait implementations with explicit unsized arguments, and item macro invocations taking an unsized type and producing trait methods. It also considers private inline `#[cfg(unix)]` modules containing only private imports and generic, method-only trait implementations. The trait names must be imported directly from `std::os::unix` or its submodules. Public items, renamed or wildcard imports, unsafe implementations, associated types and constants, and unrelated items keep a module outside that rule. The reducer also considers generic free functions that call the resolved standard panic catcher and isolated `#[derive(Debug)]` attributes whose only recorded owner is the formatting method. It can omit an entire unused function or derive. It never rewrites a live panic handler. These checks nominate candidates. It cannot establish whether an implementation is needed. The reducer uses references and instance locations to veto removals. It blanks byte ranges in an isolated copy, preserving newlines and offsets. A local Rust error rejects the proposed group for that library. Remaining groups must pass a fresh application check with a source overlay. The reducer can also propose an unused slice implementation with an associated type and a simple layout constant. A compiler side table accounts for [impl renumbering](src/reach/impl_ids.rs) after an earlier impl disappears. Only a unique match at the same retained source location, scope and definition path may change identity. All target units, retained bodies, references and concrete instances must still match after accounting for temporary build directories and those identities. Watched dependencies carry source tree hashes and an inventory of expanded hooks and compile-time checks. Any unexplained difference stops generation.

[Generic layout queries](src/layout_queries.rs) retain a private constant's expression in an inline function. Each use is resolved in the library and test builds. The pass rejects potential failures, exposed constants, overrides, pattern uses and trait reads in const contexts. Treat `needs_drop` as a cleanup hint. Rattle may answer `true` in more cases than rustc. The [cleanup check](compiler/layout_cleanup.rs) follows the element type and the selected destructor. A guarded loop or callback can still have other observable effects.

[Layout specialization](src/reach/layout.rs) can handle an ordered size and alignment dispatch around an acquire load. It requires one volatile fallback owner and one concrete load type in the original compiler evidence. It checks the expanded control flow, the predicate body and the resolved operations. It retains the selected atomic expression and adds compile-time assertions for earlier failed predicates and the selected predicate. Private trait bounds restrict the load and its callers to the observed type. This narrows the generated API. Unsupported layouts or operations leave the dispatch intact.

For a dependency in a captured application the [view check](src/reach/markers/views.rs) considers one-method local trait implementations on the standard `Path`, `OsStr` and `CStr`, selected boxed views and a `Cow` with a possibly unsized type parameter. It checks a direct forwarding owner together with its view. The [compiler wrapper](compiler/reach.rs) records concrete selections even for some calls that disappear before code generation. A surviving use or instance keeps the group. An isolated item macro must expand to just the candidate. If a denied unused import results, the [import check](src/reach/markers/view_imports.rs) requires rustc to identify the resolved declaration and compares library and test MIR across the cleanup.

The [application test](src/reach/markers/view_tests.rs) also covers a bound with no call. Removing that implementation fails the Rust client build. Changes to a nested implementation's parent must agree with the compiler's [method mapping](src/reach/impl_ids.rs). The reduced source loses public implementations and is specific to the captured application. Standalone library generation keeps the original surface.

For a local trait object with a direct `Display` delegate, the [formatting pass](src/reach/markers/dyn_format.rs) moves the implementation to the shared reference as Rattle recommends. The compiler must confirm the same vtable method and arguments after the change. The entire captured application is checked again. A caller requiring the unsized object itself to implement `Display` rejects the projection. The [executable comparison](src/reach/markers/display_tests.rs) checks width, precision and Unicode through the original and translated formatters.

The [borrowed path client](fixtures/reach/borrowed_paths.rs) exercises these passes together with the path conversion and generated module passes. The [test](src/reach/markers/view_tests.rs) builds the locked original Rust client, recaptures the edited dependency in the same application and runs the client with the emitted library in Rattle. Both versions check addresses as well as contents. They must agree on three diagnostics, including an invalid UTF-8 input.

The [trait layout pass](src/reach/trait_layout.rs) handles a single blanket implementation with a type-dependent layout constant and direct reads in the same file. It turns the constant into a statically dispatched inline function. A separate [qualification pass](src/qualify.rs) disambiguates calls like `T::drop` using rustc’s choice of trait and rechecks Rust MIR.

The [positive width pass](src/reach/widths.rs) preserves a compile-time `NonZeroUsize` check by supplying one marker implementation per selected width. It follows the Rust compiler's resolved const arguments across calls, including forwarded parameters. The report lists release widths, additional test widths, the changed functions and any refusals. The marker excludes unlisted widths, including zero. Only an application selection can use it. The [regressions](../../../clanker-docs/rattle-const-generics.md#positive-record-widths) include a separate PE caller and a strict Rattle example.

The [locked PE tests](src/reach/widths/locked.rs) exercise the capture and the subsequent six-library MIR check. The latter requests the hash dependency's `std` feature explicitly, as described in the [width results](../../../clanker-docs/rattle-const-generics.md#positive-record-widths). Run `cargo test --locked reach::widths:: -- --include-ignored --test-threads=1` in the staged environment. The [codec audit](audit/cache_codec.py) requires a completed linker survey that includes the verified width projection. It rejects changes to the count guard, marker values or any source outside the reported edits. It runs all ten original test bodies plus record counts, lists and checksums against a Rust reference. The detector depends on two unproved foreign calls, so execution does not provide a codec proof.

Both layout passes and the width pass change retained code. They run together in a separate application check after whole-item validation. A third Cargo capture compares consumer definitions and references, the selected method and ordering, the new assertions' resolved type arguments and calls in the other library bodies. It omits monomorphization records. Check `layout_validated` separately from `validated`. A failed recheck stops generation. A declined proposal has a `layout_refusal` reason. No source changes are applied to the original library.

See `target/reach/<binary>/report.json` for proposals, rejected groups, counts and labels. Each library’s `consumer_references` lists direct expression references from other units, including uninstantiated functions. Implicit and type-only uses can be absent. This inventory cannot justify removal on its own. Check `validated` and the library decisions before interpreting the results. A completed validation means the Rust checks succeeded. Rattle acceptance is separate in `probes.json` and `summary.json`. The command returns nonzero on probe failures. A generation failure is recorded as `generation` with its diagnostic. Dependents are `blocked`, and independent packages can still reach interface and MIR checks. Full-library surveys remain in `target/workspace`.

This is an experimental check. It joins references to owners using rustc’s DefPathHash, which includes the stable crate identity. Re-exports can have different printed names. The ordered comparison also checks printed names, arguments, source locations, unit headers and Cargo configuration. Treat these identifiers as specific to the pinned compiler and configuration. It cannot establish equivalent ABI, behavior, code generation or performance, preserve public APIs for other clients or cover separate test and feature configurations. Ambiguous crate names and unsupported dependency closures are rejected. The tool never removes a rejected group's compile-time checks to force a pass.

Run `cargo test --locked reach:: -- --include-ignored` for the closed-binary experiments and six focused [language probes](fixtures/reach). The tests include negative controls and require the Rattle compiler and prebuilt standard library. The [scoped thread test](src/reach/crossbeam_tests.rs) copies Bald’s locked Crossbeam source to a temporary directory and requires the cached Cargo dependencies. The original client uses native handles. A second client requires the trait without making a call. A third client uses only ordinary scoped operations. Only the third can accept the reduced module. Run `./run reach bald crossbeam_utils` to check the actual application. An accepted reduction applies only to the specific binary and configuration in that report.

The [codec audit](audit/cache_codec.py) checks the selected widths, the ten upstream tests, all prefixes of the generated records, and checksum inputs under native and forced CPU feature detection. It records the block on the detector's two foreign queries separately from the unproved execution.

```sh
python3 -B audit/cache_codec.py "$(realpath target/reach/bald)"
```

The [borrowed client audit](audit/borrowed_clients.py) needs a complete release survey with successful MIR probes for its 32 dependencies. It checks the initialized slice imports, the cloned private callback and the mutable iterator forwarding before running the same CREL, AArch64 and Mach-O cases in Rust and Rattle. A failed overall survey is reported separately from the comparison. The [SDK audit](audit/sdk_commands.py) also accepts the survey directory and the generated `sdk_client` label from the locked environment test.

```sh
python3 -B audit/borrowed_clients.py "$(realpath target/reach/bald)"
```

## Checking a client of the linker

A complete `./run reach bald --release` survey can leave the linker blocked while a client's full dependency graph passes MIR. Keep the printed report directory, including the original invocation manifest. For the ELF record client run

```sh
run=target/reach/.runs/run-YMeUr0  # substitute the directory for that invocation
./run compare "$run" fixtures/reach/packed.rs
python3 -B audit/packed.py "$run"
```

The [client selection](src/reach/client/subset.rs) checks that the failed survey finished its paired Rust comparison and accounted for every generated label. It uses the client's imports, `extern crate` declarations and qualified paths to propose library roots. A name only appearing inside a macro can be missed. A name shared with a local module can overselect. The driver must still build against the selected Cargo closure. Every dependency in it must have the recorded inputs, an unchanged generated tree and a MIR pass. A partial capture or an unchecked dependency blocks comparison.

`compare` keeps the linker failure in `application_subset` alongside the chosen roots, packages and driver digest. It still requires a proof for the client. The separate ELF audit also records executable comparisons when strict checking fails in a known dependency. Such a run is unproved. It does not make the libraries reusable outside the recorded application.

The [release client test](src/reach/client/release_tests.rs) captures the locked application once for four clients. It checks the actual chained pointer constants, command status, callback sites and allocator selection. It validates the Rust reductions and checks all generated providers before running the clients in Rust and unproved Rattle. The [allocator client](fixtures/reach/storage_client.rs) uses Bald's release dependency graph. A separate Cargo package can resolve different versions, features and concrete calls. It needs the pinned toolchain, Bazel, the Rattle workspace and room for the Cargo captures. Run the suite separately with the following command.

```sh
cargo test --locked reach::client::release_tests:: -- --ignored --nocapture
```

See the [combined results](../../../clanker-docs/rattle-integration.md#three-release-clients-from-one-capture) for the scope and panic behavior.

## Focused clients

`./run focus PACKAGE DRIVER.rs [TEST_NAME]` studies a standalone library under a small set of concrete clients. For example, run `./run focus crossbeam-utils fixtures/reach/backoff.rs cache_padded`. Supply a trusted, self-contained driver and optionally the name of a single-file integration test from the original package's `tests/` directory. This command executes native and translated code.

The [focused reducer](src/reach/focus.rs) tries whole file-backed modules and direct re-exports. It recompiles the library and all clients with each proposed cut. It checks expanded hooks and assertions, retained compiler records and the clients’ collected instances and MIR. A library-only instance belonging to removed code can disappear. It then compares executions of the driver and checks that the named upstream tests pass on the original Rust, reduced Rust and generated Rattle implementations. Check both `report.json` and `comparison.json` in `target/focus` and require a successful invocation. This scope only covers the listed clients. Use `reach` for the complete application.

## Audit trail

The final summary and `coverage.json` count all selected Cargo packages. The `progress` object separates unchanged, automatically rewritten and manual libraries that passed MIR. It also separates generated libraries from binding packages, direct failures from packages blocked by dependencies, and workspace passes from external passes. Generated helpers have their own probe records. Add `progress.passed_mir`, `progress.direct_failures`, `progress.dependency_blocked`, `native_declarations` and `partial_bindings` to recover `selected`. A larger selected set can expose new direct failures after a dependency is fixed. Counts shown while generating are provisional until provider review and the compiler checks finish.

To compare two completed surveys of the same release graph, run `python3 -B audit/release_delta.py "$before" "$after"`. The [comparison](audit/release_delta.py) verifies the captured inputs and generated package hashes, reconstructs dependency failures and lists individual packages gained and lost. It fails if a previous pass disappears or starts requiring a manual translation, even if the total increases. It reports new foreign edits and changes to build-script output separately. Its pass count excludes partial interfaces and counts only libraries that reached Rattle MIR. Use the execution and proof checks for stronger claims.

For a single package inside the full survey, run `python3 -B audit/release_scope.py "$run" bald-input-types`. Supply the package key from `plan.json`. The [closure check](audit/release_scope.py) verifies the whole capture and follows Cargo's selected library edges from that package. It lists each package once. For each direct failure it shows a shortest dependency path, how many blocked packages depend on that failure, and how many have it as their only known blocker. Counts for different failures can overlap. A sole blocker can hide a second failure that the translator has yet to reach.

The command fails for a missing package, a declaration provider used as the root, a failed or blocked library, or a manual translation in the selected closure. A dependency supplied by a checked C interface appears under `bindings` and never adds to `passed_mir`. In that case `all_libraries_passed_mir` can be true while `all_packages_passed_mir` is false. Review `foreign_edits` separately.

When two surveys record different Bald revisions, the comparison checks the two local Git commit objects. It accepts a change confined to `scripts/rattle/` and `clanker-docs/rattle-*.md` if all the other identity checks still agree. Both commit IDs and the number of changed research paths appear in the report. Fetch both commits before comparing. A missing object or change elsewhere fails the comparison.

Run `python3 -B audit/repeat.py REPORT_DIR bald-elf-relr` to compare two clean generations. Omit the package name to survey the complete release linker. Use an unused directory outside Git. Each run gets a new Cargo target and a clean Rattle staging tree with the same precomputed standard library. The command checks the sources, toolchain, Cargo selections, build logs, generated packages and diagnostics. Inspect both probe statuses in `repeat.json`. Matching failures are reproducible failures. No timing or proof result follows from matching translations.

Each command prints a unique report directory. The links `target/workspace`, `target/selection` and `target/reach/<binary>` point to the latest invocation in each scope. Resolve a link **once** before reading anything. An older command finishing later cannot change that link. Old reports stay under the adjacent `.runs` directory until cleaned. Pre-migration files are preserved as unverified legacy data.

Read `invocation.json` first. Check the directory ID, arguments, tool identities and SHA-256 digests of the listed files. A missing manifest, `running` status or missing digest means the result is incomplete or unverified. The final status records command success or failure. A failed probe can still have a complete set of diagnostics. Require both `probes.json` and `summary.json` alongside the same run’s `plan.json` or reach `report.json`. Check package labels and stages before drawing conclusions. Eligibility refers to generation. A case can pass MIR and fail proof checking. Revisions alone cannot identify local source edits.

* **unexamined** means only dependency planning ran.
* **identity** means the source files were copied unchanged.
* **compatibility** records explicit reference conversions and slice equality.
* **experimental** includes const-generic rewrites and build-script source edits. Each pass records original locations in the input to that pass, reasons and relevant derived values or edits.

Read each package's `notes` alongside its `transformations` in `plan.json`. A note can describe a construct deliberately left unchanged, including an entire set of comparison implementations generated by macros. Such a note gives no assurance that Rattle accepts the construct.
* **unsupported** records a direct blocker or the next dependency to inspect.

The compiler checks compare the Rust MIR with observable source paths intact. A Rust test harness also stores its temporary directory in every test descriptor. For a reproducible test digest, the tool asks rustc to remap the source prefix in a separate run after the exact comparison. Diagnostics include long types inline to avoid random side-file names.

## Transformation limits

1. **Derived constants.** For private inherent integer constants computed from one unsigned parameter and simple standalone method assertions, the compiler adapter records definition locations, method calls and associated constant reads. The pass walks callers back through forwarded parameters, including calls inside macros, to concrete instantiations. It emits a marker and trait per obligation. Concrete implementations evaluate the original expression or assertion in a const function in the original module. Rewritten callers use the trait projection directly. Anonymous constants force each projection to evaluate during generation, even when the calling code is dead. This can reject a crate whose invalid instantiation Rust would leave unevaluated. The compiler must bind every arithmetic operand to the intended const parameter and resolve the assertion to the standard macro before and after lifting. Open public generics, unresolved instantiations, overlapping edits, pattern references and constant reads inside macro payloads are rejected. Generic calls emitted by a macro can still supply evidence when all required edits belong to ordinary source items. The AST matcher is intentionally restricted to file-level items, primitive operations and simple assertions. It does not infer general generic expressions or translate arbitrary macros.
2. **Private helpers.** The [literal choice pass](src/specialize/choices.rs) can keep a Boolean generic function and its call sites unchanged when a whole local initializer selects literals or tuples of literals. It replaces only the `const` keyword with spaces. In library and test builds it checks the Boolean binding, both arm types, the result type, compiler references, locations and the expanded tokens. This supports function pointers and macros elsewhere in the same body. The `strict_literal_choices` test also needs GNU `objdump` and `qemu-x86_64` on `PATH`. For other private free functions with inline constant blocks and a single bool or usize parameter, each distinct resolved value gets one copy. Generated Rust is rechecked and rewritten calls must resolve to the intended copies. The pass rejects several indirect uses, alias forms, nested items and body macros. Argument and return types mentioning the parameter or containing macros are refused. After all passes, transformed packages are conservatively checked for source-location macros, caller tracking and unresolved source includes across the source tree. This can reject unrelated or inactive code. Location dependencies introduced indirectly by external macros or callees can escape this token check.
3. **Pointer conversions.** Rustc identifies shared scalar references (boolean, character, integer or float) adjusted to raw pointers in direct calls. The pass uses `::core::ptr::from_ref` so the expected pointee type still constrains the argument. For the resolved standard pointer-equality operation with shared slices it uses an inline helper that evaluates both arguments once and checks length and data address. Explicit slice element arguments are carried into the helper to preserve inference. The original length remains part of slice identity even for zero-sized elements. The pass refuses ambiguous substitutions and edits in opaque macros. For resolved standard assertions it only descends into the condition. If a rewrite would change the default panic text, it inserts the original message from rustc. It refuses missing or ambiguous messages and text with formatting braces. Arbitrary unsizing, trait-object pointers and general deref coercions remain outside this pass.

4. **Intermediate pointer casts.** For `p as *const _ as *const _` where Rust inferred the original type parameter as the intermediate pointee, make that parameter explicit. Every expansion of the source span must agree. The pass checks the expanded differences, occurrence counts and equality of Rust MIR before accepting the edits. A stringified copy, changed inference or ambiguous location can block generation.

5. **Borrowed slice starts.** For a resolved standard `NonNull::from(shared_slice).cast()`, [this pass](src/slice_start.rs) can use an inline helper for the same start address. The helper carries its [proof](src/slice_start/SliceStart.antt) of provenance, slice parts and shared storage for the original lifetime. This includes zero-length and zero-sized inputs. The translation does not dereference the first element.
6. **Constant text.** [UTF-8 folding](src/utf8.rs) handles a checked conversion of a local constant byte array with a direct success arm and a literal panic on failure. It checks compiler identities and evaluated bytes, compares test mode where applicable and retains a compile-time check against the source array. A restricted const-only ASCII pass handles the standard slice operation in initializers. It refuses runtime users, escaped function pointers and code-generation attributes.
7. **Borrowed comparisons.** [The equality pass](src/equality.rs) can give a sole `PartialEq<str>` or `PartialEq<[u8]>` implementation on a local type a borrowed operand. It retains the body and adjusts direct comparisons and reference implementations. If both forms exist, the pass requires a recognized forwarding or matching comparison. For byte views it checks the actual `as_bytes` methods in ordinary and test builds. For two calls to a shared function the [compiler adapter](compiler/equality.rs) requires the same local non-generic definition and parameter order. It accepts only direct arguments, built-in shared reborrows and a single dereference of the extra borrow. Both Rust configurations must still call the same delegate after translation. The [client](src/equality/delegates.rs) checks both directions for text and byte slices. Distinct behavior, custom inequality, unsupported explicit calls, ambiguous expansions and mixed macro and editable implementations stop the rewrite. Trait bounds and downstream consumers can still fail. A successful standalone probe covers only that configuration.

Source outside these patterns can still encounter Rattle diagnostics. Inspect the selected configuration, including test-only code. No pass is a proof of semantic equivalence or equal performance. The compiler adapter analyzes a selected library configuration using direct rustc invocations. It does not reproduce every Cargo environment variable, external file layout or toolchain flag.

## Closed application checks

Use the same Cargo release graph and pinned Rattle installation throughout. The full application capture can take tens of minutes and needs several GiB for traces. Use a temporary filesystem with adequate space.

```sh
./run reach bald crossbeam_utils crossbeam_epoch --release
crossbeam=$(readlink -f target/reach/bald)
python3 -B audit/projection.py "$crossbeam"
./run generate bald-par --release
python3 -B audit/job_queue.py "$(readlink -f target/selection)" "$crossbeam"
python3 -B audit/queue_generations.py "$(readlink -f target/selection)"
python3 -B audit/pool.py "$(readlink -f target/selection)" "$crossbeam"
python3 -B audit/iterators.py "$(readlink -f target/selection)" "$crossbeam"
```

This earlier iterator audit applies reviewed patches in a scratch package. See [automatic iterator translation](#automatic-iterator-translation) for checks of the translator's output. It compares the Cargo release, a Rust build of the adapted sources and Rattle with the real worker core. It checks the required worker library first. A failed theorem there blocks the client verdict. A separate unproved build can still measure behavior. Any other build error stops the experiment. The original generated packages, translation coverage and production sources stay unchanged.

The queue generation check uses three instrumented Rust copies of that experiment. It requires the expected schedule-by-schedule outcomes for ordinary 64-bit indices, indices near the signed boundary and a counter deliberately reduced to eight bits. The last case must reproduce stale and mixed observations after a full wrap. It uses inert tags that are safe to inspect even when the two words disagree.

Keep the specific reach directory even after running other captures. The projection audit calls `./run compare "$crossbeam" fixtures/reach/dispatch.rs` and the analogous reclamation command. Both currently fail the normal proof gate. The audit checks the failed comparison and source manifest before compiling a separate unproved executable for measurement. An unrelated compiler failure still stops the audit. The queue experiment requires GNU patch. It explicitly changes an isolated Deque copy for two-pointer scheduler tasks. The [integration report](../../../clanker-docs/rattle-integration.md) describes outstanding safety, proof and portability issues. No translator rule selects that patch.

## Scheduler, instructions and full links

The [integration experiments](../../../clanker-docs/rattle-integration.md) use the stock compiler, the existing private Rayon fork, the existing allocator and an overlay outside the production checkout. Run in this directory. Keep a release build environment identical across all commands. Use a filesystem with exec permission and several GiB free for Cargo builds and link inputs. The scripts require Python 3.11 or newer, Linux on x86-64-v3, GNU binutils, C and LLVM tools, strace, GNU patch, the staged Bazel workspace and the pinned Rust compiler components.

```sh
export CARGO_INCREMENTAL=0 CARGO_NET_OFFLINE=true
./run generate bald-par --release
python3 -B audit/scheduler_probe.py "$(readlink -f target/selection)" "$crossbeam"
python3 -B audit/optimized.py --bench
./run inventory bald bald_input_name bald_output_bytes bald_input_copy_hash \
  bald_output_digest bald_gc_pre bald_output_strtab bald_parallel_write bald_sha256 \
  bald_x86_features crc32fast fearless_simd bald_byte_search bald_pdb_model --release
inventory=$(readlink -f target/inventory/bald)
./run generate bald-elf-relr --release
generated=$(readlink -f target/selection)
python3 -B audit/parallel.py "$generated"
python3 -B audit/allocator_verdict.py "$generated"
work=$(mktemp -d)
python3 -B audit/host_allocator.py "$generated" "$work/images"
python3 -B audit/link_isa.py "$work/images" "$inventory"
for i in 1 2 3
do
  python3 -B audit/link_latency.py "$work/images" "$work/latency$i"
  python3 -B audit/link_workload.py "$work/images" "$work/trial$i"
done
python3 -B audit/latency_report.py "$work/latency1" "$work/latency2" "$work/latency3"
python3 -B audit/link_report.py "$work/trial1" "$work/trial2" "$work/trial3" >"$work/summary.json"
```

The scheduler probe diagnoses the first unsupported cases in the translated sources. The separate callback test checks for a particular verdict refusal and measures an explicitly unproved runtime with the native scheduler. The allocator command checks the positive verdict, two invalid contracts, and the four imported operations. The full build uses a separately checked producer and an unproved optimized specialization. Only the generated compression of relative relocations runs in Rattle inside this linker. The audit rejects drift in the reviewed sources, selected Cargo features, translated package or image digests. The [aggregation script](audit/link_report.py) compares the same image set and outputs, checks recorded medians against raw observations and refuses duplicate or incomplete trials. Run the timing experiment without other work on those CPUs.

To run the seven integration suites, keep the image directory from above. Each invocation returns a failure status for any failing test, including an existing failure on the native build. Run all five to compare them. The comparison verifies inputs, rechecks tests with missing execution evidence and reports shared failures. The supplementary GNU ld check uses an isolated copy of the tests that require an absolute tool path.

```sh
python3 -B -m unittest discover -s audit
for name in native rust rattle joined trace
do
  python3 -B audit/integration.py "$work/images" "$name" "$work/$name" || echo "$name failed" >&2
done
python3 -B audit/integration_report.py "$work/images" "$work/comparison" \
  "$work/native" "$work/rust" "$work/rattle" "$work/joined" "$work/trace"
python3 -B audit/gnu_reference.py "$work/images" "$work/native" "$work/gnu"
```

## Calling translated functions from the real linker

`export` takes explicit root functions. Their names select what to measure. The same rules resolve and check all chosen functions. [The generator](src/bridge/exports.rs) produces Rattle exports, a matching native ABI and separate Rust caller sources for review. The source repository is left intact. [The measurement client](audit/exports.py) checks the ABI, including structured results, and rejects a mismatch between original bodies and the Cargo units.

Run these commands after generating the reference images above. Preserve the generated run and the Bazel outputs for both sets of images. Use a private build volume with enough space for two complete release builds.

```sh
./run export bald-gnu-default-order::default_order bald-gnu-default-order::nonalloc_tie \
  bald-gnu-section-policy::name_flags bald-gnu-section-policy::array_type \
  bald-elf-hash::gnu_hash_cstr bald-elf-hash::gnu_hash bald-elf-hash::elf_hash \
  bald-elf-hash::elf_hash_cstr --release
calls=$(readlink -f target/selection)
python3 -B audit/exports.py "$calls"
python3 -B audit/owners.py "$calls" "$work/images" "$work/owners"
python3 -B audit/link_isa.py "$work/owners" "$inventory"
for n in 1 2 3
do
  python3 -B audit/owner_workload.py "$work/owners" "$work/sample$n"
  python3 -B audit/owner_latency.py "$work/owners" "$work/paired$n"
  python3 -B audit/call_latency.py "$work/owners" "$work/paired$n/calls.json"
done
python3 -B audit/owner_report.py "$work/sample1" "$work/sample2" "$work/sample3"
python3 -B audit/owner_latency_report.py "$work/paired1" "$work/paired2" "$work/paired3"
for name in native rust rattle joined trace
do
  python3 -B audit/integration.py "$work/owners" "$name" "$work/exports-$name" || echo "$name failed" >&2
done
python3 -B audit/integration_report.py "$work/owners" "$work/exports-comparison" \
  "$work/exports-native" "$work/exports-rust" "$work/exports-rattle" "$work/exports-joined" "$work/exports-trace"
python3 -B audit/gnu_reference.py "$work/owners" "$work/exports-native" "$work/exports-gnu"
```

The generated callers appear in five complete linkers. The first uses the original Rust code. The next two use the same caller with a Rust or Rattle shared library. The joined version puts the translated functions in the executable. A separate instrumented version checks every call against the Rust implementation. The evidence identifies which outputs came from an unproved producer. See the [integration report](../../../clanker-docs/rattle-integration.md) for assurance and performance limits.

The comparison returns failure for a shared failing test. Its producer coverage counts cases with a witnessed invocation and at least one logged call. The diagnostic library logs only the first call per operation per process, while comparing every result. The supplemental GNU checks run separately. The mapping audit records the number of incomplete traces discarded on worker exit and requires a complete trace with the same output for each measured build.

## Process commands and the isolated request

The [command pass](src/command.rs) recognizes Rust’s standard `Command`, local builders and a checked `&mut Command` parameter to a direct function or inherent method. It supports `new`, `arg`, `args`, `get_program`, `current_dir`, `env`, `env_remove`, `stdin`, `stdout`, `stderr`, `status` and `output`. The [compiler adapter](compiler/command.rs) checks the actual methods, receiver types and arguments. It accepts arrays, borrowed arrays, shared slices and owned standard vectors using the global allocator, each containing supported string or path types. It also recognizes forwarding `source.get_args()` directly to `destination.args`. Stream setters accept direct calls to `Stdio::null`, `Stdio::inherit` or `Stdio::piped`. They can consume a standard `File` or `OwnedFd` directly or through the standard `Stdio::from` conversion. Captured builders, indirect handoffs, layout queries and user-defined conversions stop the rule.

The [stream adapter](src/command/lib.rt) consumes the descriptor with `IntoRawFd` and hands it to Rust’s [standard stream owner](src/command/host.rs). It never calls `dup` or reopens a file. The [proof](src/command/proofs/Lib.antt) checks the nonnegative C integer range. Rattle’s model of descriptors leaves liveness and exclusive ownership to the foreign review. The [linked test](src/command/tests.rs) compares socket input, stdout and stderr, then checks for EOF with nonblocking reads after success and failure to execute.

The [import pass](src/command/imports.rs) can split a private grouped import such as `use std::{io, process::Command as Job};`. The compiler identifies each leaf in source order in the library and test builds. The pass keeps unrelated names and aliases, moves the resolved process types and Unix trait to the helper, and checks the resulting Rust through the same re-export and MIR comparison. Other source tokens keep their line and column. A group with a wildcard, a comment, an untracked process handle or too little space before another item on the same line stops translation.

On Unix the pass also recognizes a private import of `std::os::unix::process::CommandExt`, including a rename or `as _`. The compiler must confirm the imported trait and the method selected on the actual builder. The host calls `arg0` with the original OS bytes and `exec` on that builder. The failure path can return `Err(command.exec())` directly. A final immutable local can also move the error into a tail `Err`, either on its own or in a local struct or enum literal whose other fields are unadjusted locals. A successful call replaces the process. Public imports, unrelated trait bounds, unsupported extension methods and extra uses of the returned error stop the rule. The [process replacement test](src/command/exec_tests.rs) runs disposable clients on Linux.

For one Linux `pre_exec` pattern the [compiler pass](compiler/command_hook.rs) checks a move closure with a single capture. The closure passes PID zero and a shared borrow of the capture to an external function, discards its result and returns `Ok(())`. The capture must be a copyable record containing exactly sixteen initialized `u64` words. Each layer must have C or transparent layout, with no padding. The source closure stays in the Rust re-export for MIR comparison.

Before replacing the closure, the [native comparison](src/command/hook.rs) recompiles the resolved operation and any PID constructor against the selected Rust dependencies. Its optimized x86-64 code and relocation offsets must match the [host operation](src/command/host.rs) byte for byte, including calls to `sched_setaffinity` and the errno accessor. The report records the selected paths, code digest and relocations. This checks the compiled operation on this target. It does not verify the host or establish fork safety for arbitrary callbacks.

The Rust host copies the mask into the command before forking. The child runs the native operation, ignores an affinity failure as the source does and proceeds to exec without entering Rattle. The [linked checks](src/command/hook_tests.rs) compare the allowed CPU list in real children for both a valid and an empty mask, including repeated launches and a borrowed builder. Other callbacks stop translation.

A caller can test `status()` with `is_ok`, `is_err` or `is_ok_and(|status| status.success())`. For `output()` it can use `is_ok`, `is_err` or `err`, or bind an immutable local with `.ok()?` or `.unwrap()`. The borrowed forms inspect `status.success()` or borrow `stdout` or `stderr` for the standard `str::from_utf8` or `String::from_utf8_lossy`. The translator also accepts `io::Result<Output>` from a checked function taking `&mut Command`. Successful returns must come from `output()`, possibly through a standard `Result::or_else` fallback. Both sides of a handoff must agree on the callee, parameter, result and helper. Capturing the local in a closure stops translation.

A [private retry helper](compiler/command_retry.rs) may accept an `impl Fn(&mut Command)` and return `Output`. Every invocation must pass a direct, noncapturing closure and bind the returned output locally. The checker follows the callback into a borrowed builder and checks the error arm and the sole return of `output.unwrap()`. Changing a qualified path inside `impl Fn` also changes the name rustc prints for its synthetic type parameter. For that edit the translator compares typed body fingerprints with the parameter index intact. It then compares qualified MIR for the other edits in both configurations.

For `String::from_utf8(output.stdout).unwrap()` and the corresponding `stderr` case, the [compiler check](compiler/command_text.rs) requires an immutable local with uses limited to `str::lines` and display formatting. Rust validates UTF-8 and keeps the original allocation. Rattle borrows the text. Escaping handles, arbitrary buffer moves and observations of the allocation or capacity stop translation. The [tests](src/command/output_tests.rs) hold a writable descriptor to force `ETXTBSY`, close it before the retry, and check the status, separate streams, non-ASCII text, CRLF and the error for byte `0xff`.

The [exit status check](compiler/command_status.rs) accepts an immutable local initialized with `status()?` or `wait()?`. An optional `map_err` or checked error adapter may precede `?`. On Unix an imported `ExitStatusExt` also permits `ExitStatus::from_raw(word)`. The [Rattle value](src/command/lib.rt) is a copyable wait word. The [Rust host](src/command/host.rs) converts the entire word through the standard Unix extension trait and implements `code`, `success`, `signal`, `core_dumped`, `stopped_signal`, `continued` and display formatting. The raw conversion preserves bits that a portable signal enum or exit code would lose. The [linked comparison](src/command/status_tests.rs) covers all 65,536 low words and selected high bits.

A checked local can be passed repeatedly to a private helper and read again after the call. The compiler checks each consumer and requires the original Unix trait for the extension methods. Layout queries, closure captures, untracked sources, indirect calls and other escapes still stop the rule. The representation has no public ABI contract.

For a result extension method, rustc must resolve the actual implementation. The [translator](src/command.rs) checks that it maps the error and preserves the success value in both the source and the generated dependency. A provider may use the Rattle-only `NotGeneric` trait elsewhere. Its ordinary Rust check reopens the same `Sized` alias used by the [type identity pass](src/identity.rs) in a private copy, after checking the manifest and the exact generated alias. The target still uses `NotGeneric`.

The implementation may also match on `self` and move the exact `Ok` binding into `Ok`. The other arm must return `Err` from a method on the error with the supplied context. The check rejects guards, additional statements and conversions of the success value. For a dependency with native pointer or callback modules, the [provider check](src/command/provider.rs) records the resolved method at the last Rust stage and requires its entire source file to survive publication unchanged. Before accepting that evidence the translator regenerates the dependency and compares the whole package, including the native modules. The [linked test](src/command/status_tests.rs) checks ordinary exits, signal termination and a failed launch through the same adapter.

The caller stays in the Rust dialect. [A native Rattle helper](src/command/lib.rt) lends the original byte strings to [Rust’s process implementation](src/command/host.rs). It transfers ownership of both output vectors to opaque handles and lends the bytes for borrowed reads. The helper reconstructs OS errors from their codes. For other errors it passes the error kind and formatted text to Rattle’s `io::Error`. Arbitrary Rust error payloads and identical debug formatting are outside this check.

`command-dependency.json` records call sites, observed fields, handoffs and both source digests. A separate Rust build substitutes a re-export of the original types and compares typed MIR. This checks the callers. The host code and operating system remain outside the proof.

The [SDK tool audit](audit/sdk_commands.py) reuses the environment projection to compare the actual cross-package retry with a private Linux tool tree. It checks output and error handling as well as argument bytes. Run the environment test below for both this and the isolated request comparison.

Child environment edits and mutations of the parent's environment are separate operations. The closed-application pass can remove an unreferenced unsafe wrapper around the standard `set_var` or `remove_var` if rustc confirms the exact call, the absence of concrete uses, and matching retained library and test code. A used wrapper remains unsupported. Calling libc alone would leave Rattle's startup copy of the environment stale.

```sh
cargo test --locked -- command:: --include-ignored --test-threads=1
cargo test --locked -- reach::environment:: --include-ignored --test-threads=1
```

The second command captures the real `bald-wasm` release binary to obtain the concrete atomic load used by the scheduler dependencies. The [isolated request test](audit/isolated.py) translates a caller of `bald-env` and launches Rust and Rattle endpoints in all four combinations. Only this protocol and the selected dependencies participate. A separate unproved binary lets the test record runtime behavior when the strict queue check stops at the expected volatile operations.

## Volatile byte stores

The [byte-store pass](src/byte_store.rs) recognizes direct Rust `ptr::write_volatile` calls on `*mut u8` and the corresponding inherent method. The two [compiler checks](src/standard/facade.rs) compare the original qualified MIR and lints in the ordinary and test configurations using the same Rust definitions. Changes under `cfg(test)`, adjusted receivers, indirect calls and opaque macros fail closed.

The Rattle Rust dialect calls [one native store](src/byte_store/host.rs.in) per write. The [archive check](src/byte_store/native.rs) requires the volatile LLVM operation and the exact four bytes of the x86-64 store and return. The [linked control](src/byte_store/tests.rs) checks all 256 byte values and every surrounding byte against a Rust client. Run `cargo test --locked byte_store:: -- --include-ignored --test-threads=1` with the staged Rattle and LLVM tools. There is an extra foreign call. The source pointer and exclusion requirements still apply. The unproved comparison supplies no claim about timing, memory safety or synchronization.

Run `python3 -B audit/page_touches.py target/reach/.runs/<run-id>` to exercise both callers in a completed release survey. The [audit](audit/page_touches.py) checks the original source, the single store replacement in each caller, the dependency graph, the LLVM operation and the four linked instruction bytes. It runs the same [client](fixtures/reach/page_touches.rs) against the original Rust libraries and the translated libraries with one and four workers. This needs Linux x86-64 with 4 KiB pages, readable `/proc/self/pagemap`, tmpfs on `/dev/shm`, `strace`, `objdump` and the offline Rust and Rattle builds.

The [observations](audit/page_touch_calls.py) check anonymous page residency before reading the data and sparse file extents before reading the output. They also cover cancellation, deferred population, a growable mapping and reuse of a file with nonzero data. The reused-file case checks the ranges of both `MADV_POPULATE_WRITE` calls down to the final 17 bytes. The operating system observations and the linked comparison are unproved.

## Volatile queue slots

The [closed application pass](src/reach/volatile.rs) recognizes paired volatile reads and writes of `MaybeUninit<T>` by their standard library identities. It follows calls through generic methods and asks rustc which concrete payloads reach the affected methods. The supported payload is a non-dropping two-pointer record. Both the record and its uninitialized storage must have the expected scalar-pair layout, size and alignment. Only the captured client receives a marker implementation. The report lists each restricted method, access site, payload field and direct call count.

The first Rust comparison keeps the original volatile calls. A second comparison checks the generated calls against Rust re-exports in library and test builds. The [foreign implementation](src/volatile/host.rs.in) uses Rust volatile operations on opaque words. The [archive check](src/volatile/native.rs) inspects LLVM for the volatile operations and checks the resulting x86-64 code. Ordinary loads can produce identical instructions, so the machine code alone would be insufficient. No acquire or release semantics are added. The caller must still prevent data races.

This rule needs a captured application. In particular, `bald-par` by itself supplies no concrete load for the separate [atomic dispatch](src/reach/layout.rs) check in its utility dependency. The dependency test captures `bald-wasm`, which instantiates the scan in `bald-input-name`, and selects its `bald-par` closure. The [worker audit](audit/volatile_pool.py) takes a complete release linker survey with passing MIR on the four required libraries. It checks the two foreign calls that block proof before running a separate unproved client. It uses the same jobs as the [manual atomic queue experiment](audit/pool.py) and never applies its queue patch.

```sh
python3 -B audit/volatile_pool.py "$(realpath target/reach/bald)"
```

A closed application can also contain a generic volatile load with no instantiated reader. The [unused load check](src/reach/unused_load.rs) follows incoming references to the private function. It proposes removing the entire group only for uninstantiated bodies in the same source file. A live caller or an unexplained edge stops the removal. The ordinary release replay must still account for all surviving bodies and trait implementations. This rule leaves live volatile operations to their own representation checks.

## Automatic iterator translation

The [collection pass](src/bulk.rs) uses rustc to select five standard `Extend` implementations missing from the dialect. It handles direct calls with plain receivers and complete statement macros. For shared macros it materializes only the affected invocations, compares both expanded Rust configurations and checks that all original implementations still resolve. A re-export of the standard trait must preserve Rust MIR before the generated methods replace it. The [tests](src/bulk/tests.rs) include an observable `Clone` on a `Copy` element. The collection methods use the Rust dialect, including the original reservation, collection and append order.

The [predicate pass](src/predicate.rs) moves a named predicate type from a private trait method to the trait and checks both slice implementations, method calls and generic bounds. [Owned collection](src/cow_owner.rs) spells the generic `Cow` and its `IntoOwned` obligation using the dialect's type arguments. It preserves the original method body and keeps a Rust reference tree for comparison.

The [window-width pass](src/reach/widths/predecessor.rs) is restricted to a closed application. An [independent client](src/reach/widths/client.rs) can obtain separate packages with its own checked positive widths. See [fixed-width windows](../../../clanker-docs/rattle-const-generics.md#fixed-width-windows) for what this restriction means. The scheduler and queue still require the volatile review above. The [iterator audit](audit/automatic_iterators.py) checks that only the additional widths and the edge to that library changed, records the proof failure and compares two executions with the original release graph. Supply a completed linker survey where all seven required packages passed MIR or run the focused check below.

```sh
./run reach bald-wasm bald-par --release
python3 -B audit/automatic_iterators.py "$(realpath target/reach/bald_wasm)"

# With an existing full linker survey
python3 -B audit/automatic_iterators.py "$(realpath target/reach/bald)"
```

## Atomic dispatch audit

After a successful `./run reach bald crossbeam_utils`, run `python3 audit/dispatch.py` with GNU objdump on x86-64 Linux. It checks the saved report hashes, builds and runs original and staged Rust clients, compares optimized instructions and inverts the generated assertion in a scratch copy to check Rattle constant evaluation. It tests local and static clients separately and exits nonzero on Rattle client failures. Run `python3 -B audit/input_name.py` to exercise the staged library and experimental static in a fresh build of Bald's native input-name tests. The typed static is a manual audit fixture with a new unsafe representation assumption. Neither audit executes Rattle code. See [the dependency audit](../../../clanker-docs/rattle-audit.md#c3-atomic-dispatch).

## SIMD and system allocation

The [x86-64 pass](src/vectors.rs) reads rustc's register layouts and resolved operations. Private named, renamed, grouped, module and wildcard imports use one shared `rt_simd`. A Rust re-export library checks the exact signature of every operation and the caller's qualified MIR before and after editing, in both configurations. The native helper has separate Rattle contracts and [memory proofs](src/vectors/access.antt.in). Foreign vector signatures, unsupported operations and unrecognized layouts stop translation. The Rattle target requires AVX2 even for an SSE2 source. Check `codegen.review_wide_masks` for `_mm256_movemask_epi8`. Stock Rattle may split a mask outside a loop.

The [SIMD helper](src/vectors/intrinsics.rs) exposes 57 checked x86 signatures. Fourteen take an eight-bit control. Three take a narrower lane number. [Rustc](compiler/vector_controls.rs) resolves each value. The [legacy argument pass](src/vectors/legacy.rs) moves a final literal, resolved const path, checked const call on integer literals or checked const parameter into a turbofish. Expressions retain their original names. A private module may import the architecture through a glob and forward the items internally, provided rustc rules out public architecture exports in both configurations. For a parameter, all uses of its crate-private trait method must resolve to valid values in both builds. Unresolved values, public trait methods and controls outside the instruction's domain stop translation. The legacy pass rechecks operation counts and control values, then the separate import pass compares the Rust MIR exactly. For mixed explicit and legacy calls, rustc sometimes permutes the numbers on unused anonymous `i32` literals. Only that first pass can accept such a permutation and records its size. Names used elsewhere, changed values, new constants and changed parents fail.

The [byte audit](audit/vector_bytes.py) runs identical clients against Rust's architecture module and the emitted helper. It checks the results against scalar calculations, covers all 256 control values and verifies the widths of the hot loop instructions. The 256-bit Rust and Rattle loops use full-width shuffles, shifts, alignments and unpacks. Rattle emits additional operations around dynamic lookups and uses different permutations. The standalone shuffle can split into two halves. The byte audit changes the two dialect headers independently and compares the exact machine code of 259 functions. The [timing comparison](../../../clanker-docs/rattle-integration.md#does-simd-require-native-rattle) shows why the generated helper retains native Rattle. The library theorem covers its stated contracts. The raw-pointer client needs a separate execution without a proof.

The [word audit](audit/vector_words.py) checks 128- and 256-bit products, differences, shifts and signed low-word extraction on matching Rust and Rattle inputs. The [float audit](audit/float_format.py) checks the complete release formatter against Cargo and verifies exact rounding intervals from the input bits. It checks the [register barrier](src/linux/barrier.rs) and [private integer defaults](src/integer_defaults.rs) evidence along with every resolved SSE2 operation. The runs report progress and proof failures separately. See the [results](../../../clanker-docs/rattle-integration.md#floating-point-formatting).

The [CPU pass](src/cpu.rs) removes target attributes only for explicitly unsafe x86-64 functions whose required features are in Rattle's baseline. It keeps resolved standard AVX2, SSSE3 and AVX-512F queries dynamic. Each caches its own result. All three use [Rust's feature detector](src/cpu/host.rs.in) from the same toolchain, with one shared CPUID initializer. The three foreign imports still need contracts. The generated program requires an x86-64-v3 machine. The [storage passes](src/overlap.rs) support private Copy unions with checked offsets and [opaque function pointers](src/fn_storage.rs) without integer casts. Unknown access patterns and unexplained MIR changes stop their respective passes.

A [private native module](src/cpu/leaf.rs) can retain a target-specific function that takes a mutable byte slice and a shared byte slice. The module must contain just that function and private standard imports. The [compiler](compiler/cpu.rs) resolves each use to the same definition and rejects function values. A [guard check](src/cpu/leaf/guard.rs) requires the corresponding standard detector on the path to every call, including tests. The rule recognizes a positive branch or a negative early return. The feature annotation and original module bytes stay intact in `cpu_host`. The Rattle module imports a private unsafe Rust function with the same slice signature.

The [native build](src/cpu/leaf/native.rs) checks the isolated body and its anonymous constants against Rust MIR in both configurations. It compares the caller bodies and locations before the import, after the import, and again before publication. At most one standalone Rust dependency can accompany the module. Build scripts, separate storage, native symbols and edits beyond checked host macro reexports block this route. The `native-module.json` report identifies the implementation and both sets of callers. A passing Rattle probe for the caller still leaves the native code and ABI outside the proof.

The [dependency check](src/resolve/cpu.rs) removes exactly one `--extern` argument from a private copy of the complete rustc invocation. It compares expansion, module namespaces, source inputs and qualified MIR in the library and in tests. The isolated host must actually use that Rust dependency. The Cargo plan retains the edge and the dependency still gets its own Rattle result. Only the importing package's Rattle build omits that edge. The build uses a private Rust copy of the original dependency even if a reduced Rattle projection is available.

The private Rust copy uses a separate resolver and metadata directory. Stripping a procedural macro import from the full dependency can otherwise replace the metadata of an already compiled, reduced dependency with the same crate name. A [regression test](src/cpu/leaf/tests/materialized.rs) builds the reduced dependency and a first consumer, then compiles a native module using the full source, then checks a second consumer through the first.

Run `python3 -B audit/streaming.py RUN` against a release application survey or the report from `./run probe bald-output-bytes --release`. In the standalone probe the complete `bytemuck` library currently fails its own Rattle interface. The [audit](audit/streaming.py) requires `bald-output-bytes` to pass independently. It verifies the mixed build's sources, Rust compiler identities, dependency edges, flags and the linked load/store order. The [client](fixtures/reach/streaming.rs) exercises 64 offsets, the 4 MiB cutoff, small copies, untouched bounds and sparse extents against the same cases in a fresh Cargo release. It needs `llvm-readelf`, `llvm-objdump` and a filesystem that reports holes accurately. A host without AVX-512F can check the code in the binary and execute the regular path. The client never forces the unsupported instructions to run.

The [vector comparison](audit/vector_ops.py) checks a second copy with just the two dialect headers changed. Both copies must prove the library and match on optimized operations. The script checks the exact source filename behind relocated diagnostic pointers before comparing the twelve functions. It reports both client verdicts separately.

The [allocator pass](src/system.rs) uses a separate `rt_system` library. The C boundary passes pointers, byte counts and alignments. Its [Rust entry points](src/system/host.rs.in) call the pinned `std::alloc::System`. The host build uses rustc LTO, `llvm-objcopy` and deterministic `llvm-ar`. The translator checks sections, symbol names, machine bytes and relocation targets before publishing. `System` stays independent of the selected program allocator. Custom `GlobalAlloc` implementations must supply all four methods. Implicit defaults and overlapping native inputs require additional work. The generated library retains normal proof checks and adds no axioms. Automatic comparison stops at this foreign dependency.

### Executable roots and process allocators

The [executable pass](src/entry.rs) handles a single binary-only Cargo package with its default `src/main.rs` entry point after generating its libraries. It checks target configuration in the ordinary and test executable and preserves Cargo's binary and crate names. Procedure macros, renamed dependencies, separate test dependencies and library contract bundles are outside this path. Coverage counts generated executables separately from libraries. A passed MIR probe alone does not establish a successful link.

Executables can consume checked C declarations directly or through a public module. When both paths reach the same provider, the [binding check](src/bindings/shared.rs) can rebuild the intervening Rust dependencies against that single provider in the selected application. It compares both builds against the original and records the modules or shared records for replay. Foreign calls remain unproved. A variadic call that needs a rewrite alongside a process allocator still stops translation. The [executable test](src/reach/executable_bindings_tests.rs) links and runs a Cargo client of the pinned libc release through both paths.

For a private `#[global_allocator]` static the [compiler check](compiler/system.rs) resolves all four allocation shims in both configurations. They must use the same static, non-generic type and explicit implementation from a direct dependency. The [installation pass](src/entry/allocator.rs) checks that provider's system bridge and preserves the static and initializer. The [adapter](src/entry/allocator.rs.in) delegates to the original value, including its interior state. It checks layout overflow, returns aligned non-null pointers for empty allocations and leaves the original allocation live on a failed resize. The allocator is installed once at the executable root. Installing it in a library can conflict with the runtime selected by the final executable.

The [tests](src/entry/tests.rs) compare a stateful allocator in Rust and an optimized Rattle executable, including oversized growth, alignment, zeroing and release. A [separate Rattle client](src/entry/resize.rs.in) checks lengths of zero without violating Rust's `GlobalAlloc` preconditions. The [release check](src/reach/allocator_tests.rs) also requires a small vector to reside in Bald's carved region and transfers allocations between threads. The generated allocator executable is explicitly unproved with fallback disabled. The proof-requiring `build` action rejects it.

The [link pass](src/script/binary_link.rs) accepts an ordered list of Cargo `rustc-link-arg-bin` instructions for that one executable. It supports dynamic exports of individual identifiers, packed relative relocations, `-no-pie` and a single archive search directory under `OUT_DIR`. The directory must contain one regular GNU ld `INPUT` selector for a static archive resolved by `cc`. Each member must be a relocatable x86-64 ELF object. The pass records both hashes, stages the selected bytes under the search name and has Bazel verify the checksum again before linking. Other linker scripts, duplicate flags and additional search inputs stop generation.

The executable's dep-info must show no use of `OUT_DIR`. With link-only output the translator compares the link inputs across Cargo captures, withholds `OUT_DIR` from source and ignores incidental build probe files. A script that also sets source configuration or environment variables cannot use this path. The [image tests](src/script/binary_link/tests.rs) check ELF type, dynamic symbols, packed relocations, static unwinding and rejection of an altered archive. A [separate executable](src/reach/allocator_exports_tests.rs) uses Bald's build script and mimalloc dependency, compares the dynamic definitions supplied for the requested symbols against Cargo and runs the allocation API. This exercises the link policy in isolation while translation of Bald's other dependencies is still in progress.

The [allocator page audit](audit/alloc_pages.py) uses both this bridge and the generated glibc declarations. Run `python3 -B audit/alloc_pages.py target/reach/.runs/<run-id>` on an x86-64 GNU/Linux release survey that passed the selected libraries. It needs glibc's loader with `--preload`, `nm`, `cc`, `taskset` and `strace`. The same [client](fixtures/reach/alloc_pages.rs) checks the original Cargo release and generated library, including threshold crossings, zeroing, alignment, advice on whole pages inside the allocation, and failure to allocate or resize. A [test observer](audit/mallopt.c) records each process's own calls to glibc, using the checked strong alias to call the real function. Each process also runs separately without the observer. The audit reports different arena limits explicitly. [Rattle's CPU count](https://github.com/anthropics/rattle/blob/3237c1496/rattle/library/std/src/thread/parallelism.rt#L8-L22) uses the affinity mask and ignores cgroup quotas. The runtime check is unproved and doesn't install Bald's global allocator.

Use the report directory printed by each command for the corresponding audit. The `hashbrown` probe currently returns nonzero at unsized boxes in its allocator dependency. Its generated source and helper probes remain available. The audits check the report hashes and run the specified controls. Runtime-only binaries use separate targets, and the allocator audit uses `strace` to check actual failed allocations.

```sh
./run generate bald-coff-types --release
python3 -B audit/vector_bits.py COFF_RUN
python3 -B audit/vector_ops.py COFF_RUN
python3 -B audit/vector_bytes.py COFF_RUN
python3 -B audit/vector_words.py COFF_RUN
./run probe zmij@1.0.23 --release
python3 -B audit/float_format.py FORMAT_RUN
python3 -B audit/vector_bytes_bench.py COFF_RUN
./run probe hashbrown@0.15.5 --release
python3 -B audit/hash_groups.py HASH_RUN
python3 -B audit/system_alloc.py HASH_RUN
./run probe foldhash@0.1.5 --release
python3 -B audit/foldhash.py FOLD_RUN
```

The complete search library now passes MIR. The [CPU](audit/cpu.py) and [search](audit/memchr_release.py) audits require `qemu-x86_64` on the path (tested with QEMU 10.0.13), `ld.lld`, `llvm-ar` and `llvm-objcopy`. The generated package and a real COFF parser from the checkout are checked against their expected hashes. Run timing on an idle CPU. See [the results](../../../clanker-docs/rattle-integration.md#automated-byte-search) for the remaining proof failures and instruction traces.

```sh
./run probe memchr@2.8.3 --release
python3 -B audit/cpu.py MEMCHR_RUN
python3 -B audit/memchr_release.py MEMCHR_RUN
python3 -B audit/memchr_layout.py MEMCHR_RUN
python3 -B audit/memchr_bench.py MEMCHR_RUN
```

The [multi-pattern search audit](audit/aho_release.py) checks both selected Cargo units, the generated packages, their layouts, the x86-64 feature detector and the SIMD library. It requires a host with SSSE3 and AVX2. The two binaries run the [same client](audit/aho_client.rs.in) twice against a [scalar reference](audit/aho_cases.py). The required CPU dependency is checked separately and the runtime build has fallback disabled. A matching transcript is execution evidence only.

```sh
./run probe aho-corasick@1.1.5 --release
python3 -B audit/aho_release.py AHO_RUN
```

The [hash](audit/twox_release.py) and [cache](audit/cache_release.py) checks use the same detector and QEMU setup. The Cargo feature selection for the second probe reproduces Bald's selected hash library when only the cache checker is the root. Use the report directories from the corresponding probes. The [measurements](../../../clanker-docs/rattle-integration.md#hashing-and-cache-checks) distinguish the slice change from Rattle code generation and include the open proof diagnostics.

```sh
./run probe twox-hash@2.1.4 --release
python3 -B audit/twox_release.py TWOX_RUN
python3 -B audit/twox_bench.py TWOX_RUN
./run probe bald-input-cache-check --release --features=twox-hash/std,twox-hash/xxhash3_64,twox-hash/xxhash64
python3 -B audit/cache_release.py CACHE_RUN
```

The [function address pass](src/fn_address.rs) reifies a safe function item when necessary and uses `core::ptr::fn_addr` on a function pointer. It does not promise that two addresses are unique or stable between processes. The [seed comparison](audit/foldhash.py) checks deterministic outputs across implementations and copied randomized states within the same process.

### ELF constructors and hosted process inputs

The [startup pass](src/entry/startup.rs) supports one private, retained `.init_array` slot containing an ordinary C function pointer. The [compiler adapter](compiler/startup.rs) checks the pointer's evaluated relocation and the selected callback in both configurations. The generated executable retains the section and invokes the callback before Rust's `main`. Its host calls the Rattle launcher and uses the selected process allocator. The runtime build is unproved. Relative initialization order with arbitrary native archives requires a check of the linked image.

Hosted Rattle libraries otherwise see empty process vectors. The [input pass](src/process_inputs.rs) resolves reads of the arguments, environment and temporary directory and checks their Rust calls against a forwarding interface, including their imported names. A [glibc constructor](src/process_inputs/vectors.c) captures the original vectors on x86-64 GNU/Linux. The [Rattle implementation](src/process_inputs/lib.rt) reads those bytes and creates owned values as requested. That process must keep the vectors and their strings intact for its entire lifetime. The pass rejects recognized mutations in Rust and C. A foreign library can still violate this assumption.

The [startup tests](src/entry/startup_tests.rs) compare argument and environment bytes, including empty and non-Unicode values. The [allocator comparison](src/reach/allocator_startup_tests.rs) builds a small application using Bald's actual allocator, build script and startup hook. It checks the arena reserve with and without an address-space limit, explicit reserve and huge-page overrides, and the argument count in each process.

## Allocator-backed slices in a closed application

The [owner pass](src/reach/owned.rs) specializes an allocator-backed pointer for a captured set of slice constructors and consumers. It keeps the slice length, fallible allocation, raw buffer transfer and release through the selected allocator. The standalone probe above still has to handle arbitrary unsized clients. The [copy pass](src/initialized/write.rs) translates `write_copy_of_slice` with a length check before any writes and returns a borrow of the original destination.

```sh
cargo test --locked -- reach::markers::tests::storage_application_ --include-ignored --test-threads=1
cargo test --locked -- initialized::write:: --include-ignored --test-threads=1
```

The [allocator test](audit/slice_owner.py) uses a small release application with the locked allocator and hash table. It checks the separate `rt_system` probe and the four foreign proof failures before running the unproved comparison. See [the recorded results](../../../clanker-docs/rattle-integration.md#allocator-backed-slice-ownership) for coverage and limits.

## Checking an x86-64 prefetch

Run `python3 -B audit/prefetch.py` with the staged Rattle workspace, x86-64-v3 host and GNU objdump. The [audit](audit/prefetch.py) checks the digest of the actual linker functions and measures the same strided walk in three builds. The Rust control moves just the intrinsic into a non-inlined function. The compatibility client keeps the linker's index calculation and calls a [native Rattle assembly function](audit/prefetch/helper/src/lib.rt). The audit requires a verdict and inspects the optimized executable, including the loop, trampoline and address operand. It also checks a strict control with the hint removed and inspects unproved standalone and libc-linked images. The controls are untimed. A native call on every iteration would defeat the explicit inlining in the source. Automatic translation still refuses `_mm_prefetch`.

## Crossbeam and SIMD experiments

Run the following in this directory with the native build environment from above, GNU binutils, and the prepared Rattle workspace. The first two commands publish the inputs consumed by the subsequent dependency audits. Allow several GiB of temporary disk space.

```sh
./run reach bald crossbeam_utils crossbeam_epoch
./run focus crossbeam-utils fixtures/reach/backoff.rs cache_padded
python3 -B audit/input_name.py
python3 -B audit/epoch.py
python3 -B audit/slot.py --bench
python3 -B audit/scan.py --bench
```

* [Epoch](audit/epoch.py) runs the native original and staged code, including a concurrent reclamation client and a negative control for slice support. `--prove` separately tries a Bazel build against the focused utility library. This diagnostic currently fails on proof obligations and missing test-only thread support.
* [Slot](audit/slot.py) checks an independent native Rattle implementation of a replaceable atomic function pointer. The audit requires a verdict, disassembles the operations, races readers and writers and requires rejection of a plain load. Its optional loop compares with native Crossbeam.
* [Scan](audit/scan.py) combines that slot with the [proved SIMD scan](audit/nul_scan/vector_scan) and copies the two public lookup function bodies from Bald. It checks a closed build and a conditional build with one foreign CPU predicate. Both exercise the 16- and 32-byte paths. The latter build also runs with AVX2 masked in glibc. Both require an x86-64-v3 machine. A narrow vector width does not make the output compatible with an SSE2-only CPU. The optional loop replays a distribution of ELF symbol lengths. Use `--bench --symbols PATH` for an unstripped ELF of your choice.
* The slot and vector code are hand-written research implementations outside the translator. The proof of the first-zero result applies to the direct scan functions. Rattle's named static has the default function-pointer contract. The original checked slice operation remains in the Rust-dialect client. A verdict concerns MIR, with trust in the installed toolchain and precomputed standard-library results. Neither the foreign implementation nor the linked machine code is proved by these checks.

## Borrowed files and glibc byte search

On x86-64 GNU/Linux with GNU binutils, the native Cargo environment, an isolated Rattle workspace and `strace`, run the following in this directory.

```sh
python3 -B audit/byte_search.py --trace --bench
```

The [driver](audit/byte_search.py) checks an explicitly hand-written [port](audit/byte_search/checked_search) of Bald’s optimized glibc search. Its only extra assumption is the specified behavior of `memchr`. It also runs Bald’s actual serial GNU archive name reader and a separate client with a trusted Rust host for input loading, guard pages and comparison. It tests that an incorrect hit position fails the proof and that views cannot survive release or a mutable refill. This adds no translator rules.

Omit `--trace` to skip syscall inspection and `--bench` to skip timings. With `--bench`, pass `--symbols PATH` to use a fixed unstripped ELF instead of the generated test host. Use `taskset -c N` for a specific CPU. `--cargo-target DIR` reuses a Cargo build directory. See [the audit](../../../clanker-docs/rattle-audit.md#borrowed-input-and-byte-search) for the trust boundary and performance results.

## Checks

Run `cargo fmt --check`, `rustfmt --edition 2024 --check compiler/*.rs fixtures/*.rs fixtures/reach/*.rs fixtures/reach/typed.rs.in audit/nul_scan/*.rs audit/byte_search/*.rs`, `cargo test --locked` and `cargo clippy --locked --all-targets -- -D warnings`. Run `cargo test --locked -- --include-ignored` for the Rattle pointer tests, language probes and application experiments, and for an independent end-to-end Cargo fixture with generated code, generated text, custom cfgs, an environment value and a Bazel test. For results see [the workspace survey](../../../clanker-docs/rattle-feasibility.md) and [the const-generic experiments](../../../clanker-docs/rattle-const-generics.md).
