# Const generics in Rattle’s Rust compatibility mode

Bald 72d252146d, Rattle 3237c1496, Rust 2024, x86-64 Linux. Experiments used temporary copies and the installed compiler. The [translator](../scripts/rattle/translator/README.md) now performs a bounded version of the trait transformation automatically.

## Automated pass

The current implementation discovers the two widths in the original Rust using compiler-resolved call edges, including through the encoder macro. It emits separate marker traits for the slot count and the inline assertion, propagating each constraint only to the callers that need it. It leaves the bitmap representation, sorting and generic algorithm intact. A first version forwarded the value through a generic inherent constant and passed MIR, but Rattle rejected that form during proof checking. The accepted version uses the generated trait projection directly at each resolved read.

The generated encoder passed all 13 original library tests and the expanded 2,081-case Rust comparison under normal application checks. The translator now emits an anonymous constant for each concrete projection so rustc must evaluate it before publication. In disposable copies of the original source, substituting 3 or 16 for the four-byte call failed the original width assertion during generation. Independent synthetic cases exercise values 7 and 19, a renamed parameter, invalid value 31, cross-module forwarding, macro expansion, shadowing and open public callers.

The O3 comparison binary retained both calls to `sort_unstable`. Disassembling `bald_elf_relr::encode` with `objdump --no-show-raw-insn -d --disassemble=bald_elf_relr::encode` showed the same 267 instructions as the previous generated comparison binary after normalizing instruction, branch and RIP-relative addresses. Both slot loops rotate by a constant, compare against 31 or 63 and use no helper calls. The timings below describe the earlier manual experiments. This comparison measures code generation only.

## Generic Boolean owners

Bald's byte-order trait has two dependencies that the stock compiler rejects. The enum-valued constant in an impl selects on a Boolean parameter. A default Boolean in the trait tests that enum value. Splitting the impl into the two concrete cases alone lets some consumers pass, but breaks direct calls such as `Order::<B>::get32(b)` for an unknown `B`.

The [translator](../scripts/rattle/translator/src/boolean.rs) now resolves the original callee and uses an inline forwarding function on the generic owner. Each branch calls the original method on the appropriate concrete owner. Explicitly qualified constant reads in the generated impls prevent an inherent constant of the same name from shadowing the trait constant. Additional impls inherit the original variant test unless they override it. A separate Rust compile of downstream code rejects uses such as an unsatisfied generic trait obligation. This translation covers the checked graph and changes its public API.

The [three-library comparison](../scripts/rattle/translator/audit/boolean.py) passed a normal Rattle verdict. Rust and Rattle both produced 575224099 for 8,192 inputs in two runs. The optimized reversed case in each program contains a register move, a 32-bit byte swap and a return. The unchanged case has just a register move and return. The test also checks the original default, an explicit override and an unrelated inherent constant with the same name. These measurements apply to the small public methods in that comparison.

## Constants that construct a typed value

Bald's Mach-O encoder distinguishes the 11-bit and 12-bit link fields using `Stride<true>` and `Stride<false>`. Both use a zero link to terminate a chain. Rattle accepts the type parameter and rejects the direct `Self(0)` initializer in that generic implementation. It accepts a constant forwarded from a bound. The [translator](../scripts/rattle/translator/src/boolean/values.rs) emits one hidden trait per constant and two concrete implementations. The public constant keeps its name and type. No arithmetic or call to `join_link` changes.

The generic implementation acquires a bound. Rust cannot infer that the two concrete implementations cover an arbitrary `const F: bool`. The translator rejects unresolved reads, including a case where an unrelated trait would supply the wrong value. The [tests](../scripts/rattle/translator/src/boolean/value_tests.rs) compare both instantiations, exercise a renamed re-export, preserve a nonzero value in a match and take a static reference. Changing one initializer or switching a use to a different constant or flag fails the comparison.

## Boolean choices in error handling

Bald passes a private generic error function to `Result::map_err`. Its local initializer selects a pair of strings using a Boolean const parameter. Duplicating the entire function would require reproducing macros and rewriting function items. The [literal choice pass](../scripts/rattle/translator/src/specialize/choices.rs) instead puts that same `if` in an ordinary block at the same byte positions. The input is still a const parameter. The arms contain only literals or tuples of literals. Potentially failing operations, arbitrary constant expressions, changed types and shadowed parameters fail this rule.

The [client](../scripts/rattle/translator/src/specialize/choices/tests.rs) exercises both modes through function pointers, `map_err` and the success path. It includes wrapping arithmetic at the upper boundary. A strict verdict and the repeated comparison passed. The generic fallback in the executable contains a conditional jump. Disassembly of the specialized copies shows immediate additions of 7 and 15 with no selection branch. A QEMU 10.0.13 execution trace found ten calls to each specialized function and no calls to the fallback. This measures the test workload. Other callers can require a different code path.

Run `cargo test --locked strict_literal_choices -- --ignored` with the staged compiler, Bazel, GNU objdump and `qemu-x86_64` on the search path.

## Positive record widths

[The snapshot reader](../crates/bald-cache-codec/src/lib.rs#L110) requires a nonzero minimum length at compile time. Rust evaluates the inline constant for each concrete call to `Cursor::count`. The stock Rattle compiler rejected the reference to its generic parameter. Forwarding `N` with an inherent or trait constant and using that in the constructor still hit the restriction. Even a literal width failed with `Option::expect` in a constant. Matching the result of `NonZeroUsize::new` keeps the check at compile time. A concrete value of eight compiled. A zero initializer failed constant evaluation and omitting the implementation for zero failed trait resolution.

The [application pass](../scripts/rattle/translator/src/reach/widths.rs) starts with a [Rust compiler observation](../scripts/rattle/translator/compiler/widths.rs) of the constructor, `expect`, result type and const parameter. It follows generic forwarding edges and records concrete arguments, including arguments to function items. The separate test build of each edited crate can contribute more arguments. A zero or an unresolved argument blocks the proposal.

The translator retains the public generic arity, adds a bound to each affected function and emits one checked associated constant per concrete width. This deliberately limits which calls the selected application can make. A standalone probe still has to support arbitrary positive widths, so it retains the original API and reports the compiler blocker. No check moves to runtime. The [comparison](../scripts/rattle/translator/src/reach/widths/verify.rs) checks the removed block, new constant read, implementations and remaining ordered bindings in a fresh Cargo capture. The projected sources are private to the application.

The [three-crate example](../scripts/rattle/translator/src/reach/widths/tests.rs) passed the strict Rattle build with ordinary calls, a re-exported function item and a forwarding function in a separate crate. The original Rust accepted an unused positive width of 19. The restricted copy rejected both 19 and zero. The checks also rejected mutations of a retained callee, constructor type and selected constant. The [locked PE comparison](../scripts/rattle/translator/src/reach/widths/locked.rs) found release widths 8, 16, 20, 24 and 40 and additional test widths 12 and 13. The same ten snapshot tests passed on both Rust trees. A separate compiler survey of all 38 direct workspace dependents found 27 distinct positive widths, including 13. These results say nothing about the proof status of the full linker.

The [second PE check](../scripts/rattle/translator/src/reach/widths/locked.rs) ran ordinary application reduction, source translation and Rattle MIR on all six libraries, including the codec and the PE caller that forwards its const parameter. The isolated PE package selects `twox-hash` without `std`. Its test configuration failed in Rust with the missing `eprintln!` macro and five missing methods. Selecting the codec as a second Cargo root let the experiment enable `twox-hash/std` as in Bald. Cargo selected `alloc`, `std`, `xxhash3_128` and `xxhash3_64` for this check. All six passed MIR. The minimal isolated test configuration remains unsupported.

The [cache codec comparison](../scripts/rattle/translator/audit/cache_codec.py) checked the captured `bald` release graph in `run-ujHZFP`. Rust supplied 27 observed minimum widths, with 12 as an additional test-only width. Across those 28 widths, Cargo and generated Rattle agreed on 59,605 cases involving counts and lists. Both accepted 25,041 and rejected 34,564. They also matched on 25 checksum inputs and the ten original tests. The runtime comparison ran twice, including both forced CPU feature outcomes. Two foreign feature queries in `rt_cpu` block the strict check, so the executable was unproved and no independent codec verdict was attempted.

## Fixed-width windows

Rust accepts a generic `const N: usize` here. Rattle rejects the inline calculation in `slice.len().saturating_sub(const { N - 1 })`. Replacing it with a normal subtraction would lose Rust's compile-time overflow error at zero. The explicit `assert!(N >= 1)` still runs in both debug and release Rust and has a separate purpose.

The [application pass](../scripts/rattle/translator/src/reach/widths/predecessor.rs) recognizes a checked predecessor in a local trait implementation. Rust identifies the parameter of the implementing struct and the affected local supertraits. The pass leaves the assertion, the saturating subtraction and the rest of the method intact. It generates a private trait with an associated constant, using `k - 1` only for observed positive literals `k`. It adds a constraint to the affected implementations. Both the selected application and its library tests must still compile. The separate Cargo replay compares bindings, positions and the exact source digests. An empty width set provides no implementation. A library generated outside this closed application keeps the original generic Rust expression and its Rattle diagnostic.

A [comparison client](../scripts/rattle/translator/src/reach/widths/client.rs) can supply concrete widths of its own through ordinary Rust type inference. The translator reproduces the original projection, extends the set in a private copy, checks the client's Rust MIR and publishes the changed library and its dependents under separate content hashes. It checks the new closure with Rattle before attempting the ordinary comparison. `comparison.json` records the two sets of labels and attributes each added width to the client. During dispatch replay the translator retains the private source containing those same widths. The Rust reference build still uses the original release units. No caller can supply a list of unchecked widths. The [parallel iterator check](rattle-integration.md#parallel-iterators) exercised this on the real fork of Rayon.

The [three-crate test](../scripts/rattle/translator/src/reach/widths/tests.rs) used 1, 2, 3 and 9 in the application, 11 in the library tests and 43 in a separate client. That client passed Rattle's strict check and matched the original Rust twice. Rust diagnosed zero in the original and the restricted builds. The application library also rejected 43 until the client supplied evidence for it. In particular, the restricted library is unsuitable as a general replacement for the original public API.

## What the compiler accepts

Each small probe ran through the interface and MIR steps with the existing standard library interfaces. Success here refers only to these two steps.

| Rust construct | Result |
|---|---|
| Array length `[u8; N]` with a usize parameter | Passed |
| Array length `[u8; N + 1]` | Rejected at interface generation. Stable Rust also restricts this example. |
| Generic struct, forwarded type argument and method arithmetic with usize or u64 | Passed |
| Ordinary function branching on a bool parameter | Passed |
| Generic impl forwarding `const C: u64 = N` and reading it | Passed for the inherent and trait examples tested |
| Associated constant initialized with `N * 8 - 1` | Rejected at interface generation for both impl kinds with usize and u64 |
| Inline `const { 5 }` in a generic function | Passed |
| Inline `const { N }`, arithmetic, bool conditional or assertion referring to a const parameter | Rejected at MIR lowering |
| Generic const function with arithmetic and assertion, called with a concrete argument in a constant | Passed for a valid argument. Invalid input failed at compile time. |
| Inline constant calling a const function with an enclosing generic parameter | Rejected at MIR lowering |
| Tuple-valued const parameter | Rejected. The compiler lists bool, char and integers through 64 bits. Two scalar arguments computed from a concrete tuple passed. |

Rattle’s `compiler/typeck/src/checker/constants.rt` explicitly distinguishes a const function body from a value being computed now. See `check_purpose`, `first_uncomputable`, `forwarded` and `may_forward_parameter`. The last imposes an extra usize restriction for an owner in a table. The error wording alone understates the successful forwarding cases. The negative test `tests/errors/dialect/const_blocks.rs` includes a generic inline assertion. Increasing evaluation fuel cannot change this type-checking rule. These observations establish the current restriction, not a future language commitment.

## RELR experiment

The first failure is [the associated slot count](../crates/bald-elf-relr/src/window.rs#L38). Making it an inline const function exposed [the width assertion](../crates/bald-elf-relr/src/window.rs#L24) at MIR lowering. An ordinary call to a const function does not by itself guarantee compile-time evaluation.

Two temporary adaptations preserved generic code and evaluated both the assertion and slot arithmetic in a constant context. Neither added a runtime width check.

1. **Extra const parameter.** At each concrete call, supply the width and a second const argument computed by a checked const function on that width. Forward both through the intervening types, methods and macro. Width 3 failed during constant evaluation. This creates a new possible mismatch if a later caller independently supplies the second argument. Only consider it where all uses are controlled and validated.
2. **Private trait with an associated constant.** Give each concrete bitmap type a trait impl. Initialize its slot count with the same checked const function. Propagate the trait bound through callers, including the method with the original assertion. This retained the original generic arities and macro. The prototype exposed the private bitmap type to its parent module for the bound. Width 3 failed trait resolution. Production generation should use a fresh private marker when necessary to preserve source visibility.

Prefer the trait approach for private, finite sets of instantiations when the same parameter determines an invariant and a derived value. Discover the values from compiler-resolved uses, propagate bounds through all relevant callers and preserve the original expression, integer types and assertion. Reject unresolved cases, changes to public bounds, conflicts with other impls or cases where moving a check changes which instantiations are rejected. Generating implementations for observed inputs cannot cover an open public generic API. For simple helper functions, the extra scalar approach can avoid cloning the body.

## Verification scope

The two adaptations were manual feasibility experiments in an isolated workspace. No crate-specific logic was added to the translator. Both passed the usual Bazel application checks with cached results for the standard library and logic. Each passed the 13 original library unit tests. The [shared driver](../scripts/rattle/translator/fixtures/relr.rs) produced identical sorted addresses and encoded words for all 768 inputs against the unmodified Rust library. That includes 256 authenticated inputs which exercise an unchanged code path. No equivalence theorem or end-to-end link was attempted.

For a minimal illustration of the private trait technique, start with a private type `A<const N: u64>` with a constant computed from N. Keep its generic method body shared. For each compiler-resolved instantiation, emit an impl whose initializer calls a const function with the concrete argument. An example for a single instantiation follows.

```rust
struct A<const N: u64>;
trait Derived { const COUNT: u64; }

const fn count(n: u64) -> u64 {
    assert!(n > 0);
    n * 8 - 1
}

impl Derived for A<4> {
    const COUNT: u64 = count(4);
}

impl<const N: u64> A<N> where A<N>: Derived {
    fn fits(index: u64) -> bool { index < Self::COUNT }
}
```

Only apply a transformation like this if the source check belongs to the same reachable instantiations as the derived constant. A general translator cannot infer that just from seeing the same parameter name.

## Performance screening

The unmodified [RELR benchmark](../crates/bald-elf-relr/benches/relr.rs) includes fresh input copying, sorting, encoding and output destruction for 65,536 addresses. Rust 1.100.0 compiled the original source directly with optimization, ThinLTO and one codegen unit. Both Rattle binaries used O3. The runner pinned all three executables to CPU 2 on a shared cloud machine and randomized workload and executable order each round. All reported address counts, encoded word counts and fingerprints agreed.

Median microseconds per iteration across 15 rounds, with 200 iterations per measurement or 20 for shuffled inputs. Ratios above 1 mean slower than original Rust. The leading 4 or 8 is the word width in bytes.

| Case | Rust | Extra parameter | Trait | Parameter / Rust | Trait / Rust |
|---|---:|---:|---:|---:|---:|
| 4-dense | 183.6 | 215.3 | 212.7 | 1.17× | 1.16× |
| 4-clustered | 219.2 | 212.3 | 206.5 | 0.97× | 0.94× |
| 4-sparse | 411.8 | 458.0 | 353.2 | 1.11× | 0.86× |
| 4-duplicates | 161.3 | 187.5 | 203.5 | 1.16× | 1.26× |
| 4-shuffled | 2049.4 | 2276.9 | 2544.7 | 1.11× | 1.24× |
| 8-dense | 187.5 | 260.3 | 262.9 | 1.39× | 1.40× |
| 8-clustered | 199.8 | 198.8 | 236.7 | 1.00× | 1.18× |
| 8-sparse | 487.1 | 346.7 | 373.0 | 0.71× | 0.77× |
| 8-duplicates | 176.7 | 199.9 | 204.2 | 1.13× | 1.16× |
| 8-shuffled | 2290.6 | 2827.2 | 2175.2 | 1.23× | 0.95× |

Some results changed direction between a shorter six-round run and this longer one. Dense 8-byte input was slower with both approaches in both runs, while sparse 8-byte input was faster. Neither meets the performance acceptance criterion on this evidence. These measurements cannot isolate the cost of a rewrite from compiler code generation, allocator or standard library differences. Profile dense encoding separately from copying and sorting before choosing a production strategy.

## Where the dense-input time goes

Follow-up on the same commits, machine and build settings. All additional source changes were in disposable copies. Rattle itself, production Bald and the translator are unchanged. The working hypothesis was a cost for the generic workarounds or a per-address slowdown.

### Generated code

In the original O3 benchmarks, both Rattle versions of `bald_elf_relr::encode` disassemble to 587 instructions. Seven disassembly lines differ, all references to relocated addresses. For the 8-byte bitmap, the loop loads two addresses per iteration. For each address it subtracts the cursor, rotates right by 3, compares with 63, and sets a bit. A flush advances by 504 bytes. The constants are immediate operands. There is no trait call, slot calculation or runtime width check in that loop.

With rustc 1.100.0 and ThinLTO the disassembly of the same function in the instrumented builds was identical for the original and both translated Rust sources. Rust uses a rotate left by 61 and an unsigned comparison with 62, equivalent to Rattle's rotate right by 3 and comparison with 63.

The sorting code differs. The dense generator already emits ascending values. Both standard libraries scan for an ordered run. Rust's `ipnsort` chooses one of two loops based on the first pair, then branches directly on the adjacent comparison. Rattle's `library/core/src/slice/sort/insertion.rt` computes `falls` once and compares each subsequent comparison result to that boolean. In the benchmark binary the unrolled scan uses `setb` and a second comparison for each pair. This is a plausible explanation for the sort-only gap, without proving the cost of an individual instruction.

### Separate measurements

Temporary Rust-compatible harnesses used the original generator and checked 1,042 output words and fingerprint 7196989888770619039 for dense 8-byte entries. The presorted variants supplied an already ordered slice to the same encoding macro. One allocated a fresh output vector each iteration. Another cleared and reused a vector with capacity for the expected output. The diagnostic harness also checked presorted output against ordinary encoding, and checked the reused output after the timed loop.

A first pass used 15 randomized rounds pinned to CPU 2. Each row measures a separate operation or variant. Do not add or subtract independent medians to estimate exact component costs. All times are microseconds per 65,536-address batch.

| Operation | Rust | Trait | Extra parameter |
|---|---:|---:|---:|
| Original end-to-end benchmark | 198.0 | 207.6 | 230.6 |
| Clone input and drop it | 34.5 | 31.3 | 32.6 |
| Copy into an existing input buffer | 29.5 | 26.7 | 28.2 |
| Sort already ordered input | 44.9 | 68.1 | 74.7 |
| Encode in place including sort and output allocation | 143.6 | 210.8 | 221.9 |
| Presorted with fresh output | 95.7 | 107.2 | 89.5 |
| Presorted with reused output | 102.5 | 90.2 | 96.5 |

In separate syscall traces, increasing the original benchmark from one to 101 iterations left the count of mmap, munmap, mremap, madvise, mprotect and brk calls unchanged for both Rust and the trait variant. This rules out repeated use of these system calls as the cause for this input. Userspace allocator costs remain possible.

### Controlled follow-up

I changed one statement in a temporary copy of the trait variant. At the point where the encoder sorts its mutable slice of u64 addresses, the experiment calls `sort_unstable()` only if `!addrs.is_sorted()`. This preserves the sorted contents for integer inputs, including duplicates. It does not assume any particular input order. Both scans can run on a partly ordered input. This would be inappropriate as an unconditional translation rule for arbitrary element types or comparators.

The modified binary passed the usual Rattle application checks, all 13 library unit tests and byte comparison of the [driver](../scripts/rattle/translator/fixtures/relr.rs) against Rust for 768 cases. The guard changes the sort path in the ordinary encoder. The separate authenticated encoder is unchanged.

The second run randomized both operation and executable order in each round, pinned to CPU 2. Numbers below are medians in microseconds per batch. The end-to-end rows use the unmodified benchmark driver. Counts and fingerprints agreed. For dense 8-byte inputs and component tests there were 41 rounds. Other inputs had 21 rounds.

| Case | Iterations per round | Rust | Trait | Extra parameter | Trait with guard |
|---|---:|---:|---:|---:|---:|
| 8-byte dense | 130 | 139.3 | 164.2 | 170.6 | 123.8 |
| 4-byte dense | 100 | 166.8 | 198.8 | — | 138.8 |
| 8-byte sparse | 55 | 447.4 | 404.4 | — | 335.2 |
| 8-byte shuffled | 10 | 1832.6 | 2011.6 | — | 2185.4 |
| Sort already ordered input | 320 | 37.4 | 57.5 | 62.3 | — |
| Encode in place including sort and output allocation | 140 | 113.4 | 157.7 | 161.5 | — |
| Presorted with fresh output | 220 | 80.6 | 76.2 | 81.5 | — |
| Presorted with reused output | 220 | 78.6 | 74.5 | 72.4 | — |

The clearest reproducible contributor was scanning the sorted input. The 40% overall regression from the earlier screening varied in size. There was no consistent cost for the translated bitmap arithmetic. The guard reduced 8-byte dense time relative to the unguarded trait variant by about 25%. The ratio of medians was 0.75 with an approximate 95% interval of 0.70–0.85. Against Rust it was 0.89 (0.76–1.01). On shuffled input the guard compared with the unguarded trait variant was 1.09 (0.89–1.18). These are percentile intervals from 3,000 bootstrap resamples of paired rounds. They describe within-run variability on a shared VM and do not account for between-run variation, changes in code layout or machine differences.

Keep the const-generic strategy independent of sort optimization. Before adopting a guard, test representative linker traces, especially long ascending prefixes with late inversions, and compare on a quiet machine. A split scan that continues from the first inversion could avoid duplicate work, but would require a sorting implementation that accepts that information. No production or translator optimization was installed.
