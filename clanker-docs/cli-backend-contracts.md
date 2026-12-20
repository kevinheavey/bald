# CLI effects at the backend boundary

The [argument ownership checks](cli-argument-ownership.md) establish which words belong to each option. The checks below follow those choices through automatic driver selection and into the four output formats.

The milestone ends at the CLI-to-backend handoff. For each supported option family in the [spelling inventory](#native-spelling-and-operand-form-coverage), the review needs to identify the resolved request, the rules that can override or scope it, and the backend observation or diagnostic that distinguishes the outcomes. Each rule needs a proof on the production path with its input bounds stated, and an independent link or diagnostic check. Automatic driver selection needs the same evidence for dispatching that request. Changes to the grammar must trip the inventory checks, and mutation and performance results belong alongside their affected rules.

**Status: open.** The inventories account for grammar spellings, including compatibility entries. The sections below record the families with behavioral evidence and the limits of each check. A spelling count or a passing link total alone does not close a family. All production changes accumulate in [#37](https://github.com/kevinheavey/bald/pull/37) and the proofs and reference checks accumulate in [#38](https://github.com/kevinheavey/bald/pull/38).

In December 2026 the Kani harnesses that compiled production files into test crates with `include!` were deleted rather than rebuilt, and their commands were removed from the blocks below. Sections that describe such a harness record what it established when it ran. Those properties are no longer re-checked; the link surveys and native tests that remain are listed with each section.

The [CLI precedence review](cli-option-precedence.md) follows earlier failures from argument recognition to file access. It covers repeated options, MinGW forwarding and the distinction between a disabled graph and a conflicting ordering request.

The [family evidence index](cli-proof-coverage.md) links individual rules to their production harnesses and link observations. Run `python3 scripts/check-cli-proof-coverage.py --unindexed` to list the families that still need an index entry.

| Boundary | Evidence |
| --- | --- |
| Automatic driver | The detector proof selects the first eligible loose object among two objects and one archive. An induction proof checks the retained input count and the active binary scope during fallback for arbitrarily many transitions. The link survey checks required archive extraction, raw payload bytes and which backend diagnoses an invalid option. |
| Wasm spellings | A test assigns each of the 218 named spellings in the argument-role inventory to one of 89 primary effects. A duplicate or unclassified spelling fails the test. This measures inventory coverage. Each effect still needs its own semantic checks. |
| Wasm command line | The parser matrix runs 1,350 histories, interleaving two entry requests or operands with six output-mode sequences. It checks the exact symbol, output kind and relocatable-entry diagnostic. Cases include a Unicode name, an option-looking operand and an explicit empty name. |
| Wasm resolver | The existing Kani entry proof covers every valid UTF-8 name up to four bytes and symbolic changes of output mode. The diagnostic proof covers relocatable output with any combination of unstripped compression, a named entry, section collection and two worker errors, for every machine-sized error limit. It checks each message byte at every output position and the first position after the last message. The parser tests and wasm-ld survey exercise the actual worker operands and diagnostic text. |
| ELF | The image test reads the relocatable ELF header after two command-line entries compete with a script entry. Two script policy harnesses check explicit entry, script entry (including non-UTF-8 symbol bytes up to length four), and GNU versus LLD fallback with or without a replacing sections script. |
| Mach-O | The arm64 image test translates the file offset in the unique `LC_MAIN` command to a virtual address and compares it with the expected symbol after dead stripping. The same commands run against ld64.lld. |
| PE/COFF | Six histories exercise `/ENTRY` and `/NOENTRY`. The test reads the DLL header and checks for the chosen export RVA or zero. Bald's native personality lets a subsequent entry re-enable it. In lld-link mode, any `/NOENTRY` keeps it disabled. The reference lld-link receives the same six histories. |

The native image checks use concrete objects. The ELF harness starts with the parsed CLI state. It leaves script parsing and augmenting `INSERT` scripts to other checks. General positional effects, the remaining option families across drivers, and automatic selection outside the cases below remain open in the broader milestone.

## Reproduce

```sh
python3 scripts/kani.py bald-wasm-output-kind
cargo kani --tests -Z stubbing -p bald-args-state --harness explicit_elf_entry_overrides_script_entry_and_script_defaults --harness elf_script_entry_preserves_symbol_bytes
cargo test -p bald-wasm-args --test entry --test option_effects
cargo test -p bald --test elf_options_output relocatable_link_honours_an_explicit_entry
cargo test -p bald --test macho_option_outputs the_last_entry_operand_names_the_function_in_lc_main
cargo test -p bald --test pe_options_debug named_and_disabled_entry_requests_reach_the_pe_header
cargo build -p bald
python3 scripts/verify-wasm-output-kinds.py --linker target/debug/bald --reference wasm-ld
```

Use the pinned toolchain's LLD for the reference survey. The native tests require the target assembler and object inspection tools.

The full Wasm survey made 2,819 comparisons on this branch. In disposable checkouts, forcing a named entry to `main` failed the existing symbol proof, and moving worker errors after all output errors failed the new diagnostic proof.

## Wasm memory size diagnostics at layout

With `--initial-heap=1 --initial-memory=1 --max-memory=1` and a 65536-byte layout base, pinned LLVM 23.1.5 reports five errors. Heap alignment comes first. Initial alignment and size follow, with 65537 bytes required. Then maximum alignment and size follow, with 65536 bytes required because the explicit initial request rounds up to one page. Bald previously returned just the heap error. The public-entry Kani assertion also failed on that result from the parent revision. Production commit `5f332f4dfb` corrects it. Commit `d996e501c7` makes a failed check return a typed rejection that borrows the memory configuration and retains its layout inputs. Its diagnostics method uses the same checks to collect the ordered errors only when requested. The existing Wasm error budget applies before formatting the final report.

Four Kani harnesses check the production evaluator for memory32 and memory64 with standard and one-byte pages. Each heap, initial and maximum request independently takes one of seven byte counts (zero, one, 65535, 65536, 65537, the CLI cap minus 65536, or the cap plus one). The layout base ranges from 1 through 65536 bytes. At every message position the proof checks the typed error and its numeric payload. This diagnostic matrix uses non-shared memory and an explicit or automatic maximum. A separate public-entry proof checks that the returned list has five entries for the one-byte-request example. The production regression asserts each entry and payload. A native table test compares the complete returned vectors in 6,860 configurations. Using the layout base plus heap instead of the winning initial request for maximum validation failed both the report count and message-position checks in the Wasm32 standard-page proof. Modeling the returned vectors directly for the whole symbolic matrix exceeded the local solver memory limit.

Four existing arithmetic harnesses independently compare success, failure and all successfully resolved fields with a 128-bit byte-count model across arbitrary 64-bit inputs, page sizes, address widths, fixed and automatic growth, explicit maxima, shared memory and PIC. The encoder proofs cover the order of the flags and counts, each unsigned encoded field and the longest 22-byte descriptor. The independent input bounds for ordered diagnostic payloads are narrower. A Wasm32 memory with one-byte pages still needs a representable page count even at the 4 GiB boundary.

Both the named and automatically selected Bald drivers ran 192 memory configurations and 264 ordered diagnostic comparisons against pinned `wasm-ld` apiece. The latter use 32- and 64-bit objects, final and relocatable output, both argument orders, and unlimited, truncated, exact and excess error budgets. The survey checks the absence of an output file on failure. Cases include signed operands whose conversion and subsequent page rounding wrap on LLVM's rejected path.

The optimized descriptor microbenchmark called the policy 10,000 times per process. Compared with the parent, default pages used 1.30% fewer guest instructions, shared PIC used 1.26% fewer, and fixed growth used 0.55% fewer. An explicit maximum with one-byte pages used 2.76% more (about four instructions per call). Across three alternating Callgrind pairs of complete debug-build links, median instruction counts changed by −0.004% for default pages, −0.005% for fixed growth, −0.012% for shared PIC and −0.004% for the explicit one-byte-page maximum. These are Cloud instruction counts.

```sh
python3 scripts/kani.py bald-wasm-memory-policy
cargo test --locked -p bald-wasm-memory-policy
python3 scripts/verify-wasm-memory-options.py --linker target/debug/bald
```

## Wasm strip modes and named section retention

The final and partial writers treat input custom sections and synthesized metadata differently. The custom-section proof passes every valid UTF-8 name of up to 13 bytes to the production filter under each validated stripping policy. Exact bitcode section names are discarded. The debug prefix includes its trailing underscore, so stripping drops `.debug_info` and retains `.debug`. An ordinary section such as `.llvmbc.extra` survives with its payload. Thirteen bytes includes that longer near-match. The proof uses the first valid UTF-8 chunk of 13 arbitrary bytes, allowing any shorter name to end at an invalid byte. Hash seed initialization is deterministic and the unwind bound is 16.

Kani also follows all, debug and compression requests through production link validation for executable and partial output, then calls the writer’s metadata predicate. A real hash set contains `name`. The selected key is either `name` or the absent `producers`. This checks both sides of the named exception with the standard collection lookup intact, including rejection of partial compression. The unwind bound is five. The two harnesses passed 571 and 2,858 checks respectively and reached all four coverage probes. Widening the debug prefix to `.debug` in a disposable production checkout failed the symbolic-name assertion.

The survey builds a real Wasm32 object with DWARF relocations and distinguishable custom payloads. Across 480 direct links it checks the entire custom-section name set, marker payloads, retained producer and feature bytes, module name and function-name map for partial and final output. It varies five strip histories, all eight subsets of the three metadata names, and keep options before or after strip options. A named debug section still follows debug stripping. Pinned wasm-ld, named Bald and automatic Bald run each command.

Another 144 links consume partial objects from either automatic Bald or pinned wasm-ld. Six first-stage policies cross six final-stage policies for each producer/consumer pair. The final link can synthesize a new `name` section from linking symbols even if the first link stripped it. Producers and target features need surviving input, and DWARF survives only if both stages preserve it. These fixtures cover a single native Wasm32 object, final executable and relocatable output.

```sh
cargo kani --tests -Z stubbing -p bald-wasm-options --harness custom_section_filter_preserves_every_other_bounded_name --harness strip_and_named_exceptions_reach_the_section_writers
python3 scripts/verify-wasm-section-retention.py --linker target/debug/bald
```

## Wasm command exports and constructor dispatch

An explicit export of `__wasm_call_ctors` (required or optional), an entry naming it, or an input reference takes constructor dispatch away from the linker. In an executable or PIE, each suppresses the implicit archive lookup for `__wasm_call_dtors`. A wildcard export has a different effect. With `--export-all`, the linker can extract the destructor archive member and expose the constructor dispatcher, yet calls to an exported function leave constructor dispatch to the caller.

The archive-root proof calls the predicate shared by archive resolution and garbage collection. It varies all five resolved output kinds, the input reference, wildcard and dynamic export flags, and an absent entry or one of the two dispatcher names. Required and optional export lists each contain zero to two names drawn from those same symbols, in either order and with duplicates. The two names differ late in the actual string comparison. The existing `output_kind_induction` proof checks the initial requests and the effect of one more mode switch from every prior request state, including conflicts. The archive-root proof starts at its five successful output kinds and uses deterministic hash seeds. A single harness that also ran link validation exhausted the verifier memory on this host. The separate mode transition took 0.74 seconds and the archive-root check took 136 seconds of verification time. Omitting the optional list in a temporary mutation failed the archive-root assertion.

Five instruction-level harnesses check the real command wrapper. One decodes every 32-bit target index with zero parameters and both dispatchers absent. Four check the instruction stream at arities zero through three, each for every target from 0 to 127 and all four combinations of optional constructor index 128 and destructor index 255. They check the canonical operands, argument order, the target call between the dispatchers, and the end of the function body. The unwind bounds are 20 for the archive-root predicate, five for argument forwarding and seven for the full-width target index.

The link survey checks every inventoried entry and export spelling in 17 histories, six output-mode histories, Wasm32 and Wasm64, with and without an input reference to the constructor dispatcher. Named and automatic Bald agree with pinned wasm-ld on all 1,224 links. The survey checks the exact archive extraction report on successful links and the diagnostic and absence of an image on rejected links. Node runs all 408 ordinary executable outputs. Its host import records constructor and destructor effects across repeated two-argument calls, then exercises explicit constructor dispatch when exported. The survey checks PIE and shared outputs at link time. Before and after enabling the proof module behind `cfg(kani)`, the optimized `bald-wasm-image-layout` object was byte-identical (240,696 bytes, one code generation unit, LTO and debug info disabled).

```sh
cargo kani --tests -Z stubbing -p bald-wasm-options --harness explicit_constructor_dispatch_controls_the_destructor_archive_root --solver minisat
python3 scripts/verify-wasm-command-exports.py --linker target/release/bald
```

## GNU optional operands and native path fallback

GNU `-G` without a numeric operand selects a shared output. With a digit-leading word, it owns the word and validates a small-data threshold. In `ld.bfd -G 08`, the parent released the invalid octal word back to the parser. If `08` existed as a valid object, Bald linked it and produced an ELF shared object. GNU ld 2.44 rejected `08` as an invalid number. The reference comparison exposed this mismatch. The previous spelling harness encoded the parent’s classification. The corrected ownership assertion fails with the old predicate and passes with the fix.

The early scanner and the semantic parser call the same operand selectors. The argument cursor keeps a declined word for the next handler. GNU-style `--threads` accepts numeric-looking operands for validation and leaves an unclaimed word alone. Native path handling can accept a decoded path, report a conversion error, or decline a word so the normal UTF-8 handler can process it.

The cursor harness considers zero through two following raw words, with or without a queued joined operand. An arbitrary optional success or error represents the handler’s decision. The harness checks exact word identity, repeated declines, preservation of every remaining word, and exhaustion. The numeric spelling harness checks every ASCII final byte for a single byte, a leading zero, and a hexadecimal prefix. The `08` regression follows the actual cursor and checks that the next positional file survives. Removing replay in a disposable checkout failed the exact-word assertion. Numeric conversion uses Bald’s documented pre-C23 GNU policy. Host binutils builds can accept a binary numeric prefix as an extension.

The Linux x86-64 link survey runs GNU BFD alongside named, explicitly selected and automatic Bald invocations. It places real object files under six invalid numeric names, compares diagnostics with and without a second object, and checks separate and joined forms of `-G` and `--gpsize`. Successful links verify the ELF type and the executable exit value. The 284 small-data links and 26 Bald worker/path links passed. The latter exercise an option-looking next word, an out-of-range worker count, and UTF-8 and non-UTF-8 output paths. Automatic ELF also inherits the worker count as its ThinLTO job count. Hexadecimal `0x2` needs an explicit decimal ThinLTO override in that personality.

```sh
cargo kani --tests -p bald-args-spelling --harness a_declined_operand_is_replayed_once_and_an_accepted_result_consumes_only_its_word
cargo kani --tests -p bald-args-spelling --harness gnu_optional_operands_resolve_numeric_looking_words --harness an_invalid_octal_g_size_is_owned_and_cannot_become_a_positional_file
cargo test --locked -p bald-args-parser --lib semantic_dispatch_agrees_with_early_option_boundaries
cargo test --locked -p bald-driver-options --test gnu_operand_roles
cargo test --locked -p bald-args --test arguments a34_args_16
python3 scripts/verify-gnu-optional-operands.py --linker target/release/bald
```

Guest instructions were measured on Linux x86-64 with Callgrind, an optimized build with LTO disabled, and three alternating run pairs. The parser performed 64 parses of a 32-times-repeated pattern. The whole-link fixture linked a single object with one worker, cached and incremental results disabled, and compared the output hashes. Positive values mean more instructions than the parent.

| Input | OS-provided argv, parser only | Reused string literals, parser only | Complete GNU ELF link |
| --- | ---: | ---: | ---: |
| Ordinary arguments | -0.027% | +3.299% | +0.000% |
| Accepted optional operands | +0.460% | +0.571% | +0.023% |
| Declined optional operands | -0.062% | +3.118% | +0.002% |
| Non-UTF-8 output path | — | — | +0.006% |

The first implementation used 6.55% more instructions on the ordinary string-literal case. The extra instructions were concentrated in libc's short byte comparison during GNU abbreviation lookup. With allocated argv the increase on that version was 0.002% for ordinary arguments and 1.50% for repeated accepted operands. The published cursor inlines the claim and writes back only on a decline. These measurements cover instruction counts on the listed workloads. Bare-metal link latency remains unmeasured.

## Wasm ordered symbol wrapping

The parser records each wrap name once, at its first occurrence. Archive resolution considers those requests in order. A request succeeds when the symbol table contains its name at that point, or when the name is the real or wrapper alias of a previously selected original. Extracting a wrapper can introduce symbols for later requests. The writer takes a `ResolvedWraps` from this process. The LTO visibility check recognizes requested originals and their two aliases using indexed membership.

Three Kani harnesses run the production cursor. For the two requests `x,d`, each availability result is independent. The proof checks which name is queried, whether each is retained, their order and exhaustion. For `__real_x` and `__wrap_x`, the prior selection is either `x` or `z`, current availability is arbitrary, and the selected vector starts with capacity for one more name. Each proof checks the resulting names and exhaustion. A fourth harness proves the prefix decision and every retained suffix byte for all ASCII names of length zero through twelve. The native tests exercise the actual collection for every four-request history over four names and check the effective options for every two-name selection, plus empty and already prefixed Unicode originals. The proofs start at the archive decision boundary. They leave the standard library tree, arbitrary-length archive extraction and LLVM outside the symbolic model.

The survey compares pinned wasm-ld with Bald's named and automatic drivers on Wasm32 and Wasm64. Automatic invocations use the explicit emulation hint. Its 1,008 native archive links check 42 histories, both archive positions, both choices of an eager definition, exact extraction rows, and the executed function result. Another 24 links put only a nested wrapper in an archive. Placing the original request before its alias is the only ordering that extracts this member, for both alias spellings. The 12 strict cases distinguish a successful redirect from a diagnostic naming the unresolved `d` in the extracted member and check preservation of an older output. The 72 full and ThinLTO links check a direct link and a relocatable link followed by a final link. A wrapped call that passes through `__real_a` returns 67, and the original returns 17. The three drivers produced 1,086 modules that were executed with Node 24.19.0. The reference was wasm-ld 23.1.5 and the bitcode producer and Bald adapter used LLVM 22.1.8.

Removing the previously selected alias from the production acceptance rule made Kani fail the expected selected-count assertion. Kani 0.68.0 verified the two alias steps in 4.4 and 4.9 seconds, the two ordinary requests in 40.0 seconds and the bounded prefix in 25.7 seconds on this host. A separate attempt to model the standard library tree through repeated inserts exceeded the available memory. The family index credits the archive and alias proofs. Duplicate insertion has exhaustive native evidence for the stated alphabet and length.

Optimized parent and candidate standalone linkers ran on one pinned CPU, one linker worker, with cache and incremental mode disabled. Each figure is the change in median Callgrind instruction count across three alternating pairs. All paired outputs were byte-identical. Rust crate LTO was disabled for both builds. The bitcode cases use LLVM full LTO and count the instrumented linker process. These small-fixture measurements leave large production-link wall time unmeasured.

| Fixture | Instruction change |
| --- | ---: |
| Native, no wraps | -0.019% |
| Native, two active | -0.581% |
| Native, late duplicate | -0.018% |
| Native, 64 active | -7.892% |
| Native, 64 mixed | -3.534% |
| Bitcode, no wraps | +0.013% |
| Bitcode, 64 active | -3.278% |
| Bitcode, 64 missing | -6.823% |

```sh
cargo test --locked -p bald-wasm-options --test wrap_projection
cargo kani -p bald-wasm-names --lib --harness wrap_alias_lookup_removes_exactly_one_complete_prefix --solver minisat -Z unstable-options --cbmc-args --arrays-uf-always --object-bits 12
cargo kani -p bald-wasm-names --lib --harness a_real_alias_requires_a_present_symbol_or_a_previously_selected_original --harness a_wrapper_alias_requires_a_present_symbol_or_a_previously_selected_original --harness a_second_unrelated_request_uses_only_the_current_symbol_table --solver minisat -Z unstable-options --cbmc-args --arrays-uf-always --unwindset memcmp.0:10 --object-bits 12
python3 scripts/verify-wasm-wrap-order.py --linker target/release/bald
```

## Wasm positional archive extraction

Two providers and a permanent root distinguish eager loading, lazy extraction and transitive demand. One provider defines `apple`. The other defines `pear` and references `apple`. A separately compiled root either references `pear` or references neither symbol. Each provider can be a loose Wasm object or a single-member archive. Both input orders run through 30 pairs of option sequences. A missing `--end-lib` leaves the scope open at EOF.

For a physical archive, `--whole-archive` controls eager loading, including inside `--start-lib`. For a loose object, the lazy scope controls loading even when whole-archive is on. An eagerly loaded or demanded `pear` requires the definition of `apple` in either order. The independent expectation calculates this closure from the input positions and the explicit dependency. Accepted relocatable links must contain exactly the expected defined functions and no unresolved symbol. Rejected links must report the expected first scope error and leave no output.

That part of the survey checked 960 complete Wasm symbol tables and 480 rejected invocations across automatic Bald, named Bald and pinned wasm-ld. The corpus includes both dash forms and repeated, nested and stray scope controls. A second fixture varies the position of an eager root before, between or after two providers of the same strong symbol. Either provider can be an eager or lazy loose object, a normal archive or a whole archive. A unique function from each provider makes the winner visible in the output. If an earlier lazy provider has already satisfied the root when a later eager provider arrives, both now define the same symbol and the link must fail. If the root arrives after that eager provider, the earlier lazy archive can remain unselected. Both provider orders gave 168 exact symbol tables and 120 duplicate-symbol rejections. The combined 1,728 links use native Wasm objects, regular archives and relocatable output. Rejected links check the first error and absence of an image. LLVM may continue printing later errors.

Two Kani harnesses verify the provider lookup and member-selection operations used by Wasm's resolver. Each uses three input members. One index has three unique definitions in non-sorted order. In the other index the first and third members both define the same symbol. For every machine-sized symbol ID and every prior subset of selected members, lookup must return the earliest available provider or no provider. Forcing or returning any one member must change only that member's eligibility. A second lookup must reflect the change, including exposing an earlier provider again. Both production index constructors and lookups run with unwind five and host backtraces disabled. Kani reached all six coverage probes. Reversing the scan of competing definitions in a disposable index made the earliest-provider assertion fail. The proof fixes the provider lists. It leaves the heap implementation and unbounded archive histories outside its domain.

A native test exercises the production extraction queue directly in 256 cases. It varies both sets of demanded symbols, including an absent symbol, and which member was forced between two extraction decisions. It checks the selected members against a forward scan independent of the heap. Removing the queue update for the next competing provider in a scratch build lost member 2 and failed the test.

```sh
python3 scripts/kani.py bald-archive-providers
cargo test --locked -p bald-archive-providers --test positional_extraction
python3 scripts/verify-wasm-archive-scopes.py --linker target/release/bald
```

## GNU PE header switches and preservation of unrelated choices

GNU PE exposes six pairs of options that set or clear independent DLL characteristic bits. Kani applies each of the 12 spellings to the production handler from arbitrary prior integrity, exception handling, binding, isolation and driver choices, and all three terminal-server states (unspecified, enabled, disabled). This covers 96 possible prior states and 1,152 transitions. After each transition the selected field has the requested polarity and all five others retain their exact values. This property composes across any sequence of these switches. The existing `resolved_pe_options_select_only_their_documented_header_bits` proof checks the separate backend encoding. Changing `--no-bind` to write the isolation field failed the transition assertion.

The survey compares GNU ld 2.44 with named and automatically selected Bald drivers. It reads the six bits at offset 70 in the PE optional header and checks the DLL flag separately. For both PE32 and PE32+ EXEs and DLLs it checks defaults, all 144 ordered pairs of double-dash switches, single occurrences under both dash forms, and two histories that set or clear all six bits. The inventory check requires all spellings in these six GNU families to have an expected effect. All 2,052 links passed. These checks cover the encoded flags. Runtime loader enforcement lies beyond the CLI handoff.

```sh
cargo kani --tests -p bald-args-pe-gnu --harness one_gnu_pe_header_request_preserves_the_other_five_choices
cargo kani --tests -p bald-pe-driver-lld-options --harness resolved_pe_options_select_only_their_documented_header_bits
python3 scripts/verify-pe-relocation-options.py --linker target/release/bald --gnu-ld ld.bfd
```

## Native driver selection at the semantic parser

A named program starts in one of six native grammars. PE emulation can turn an LLVM ELF program into MinGW, or an automatic, conventional or BFD program into GNU PE. An eligible conventional `ld` can also select Mach-O. The early scanner takes this initial grammar as a value, so a caller cannot independently supply a contradictory LLVM-name flag. The Wasm frontend still selects its own grammar.

The semantic parser receives a `ParserDriver`. Its 13 values cover the eight final grammars, the three GNU PE table choices, PE emulation under COFF or Mach-O, and the ELF case where a flavor-bearing name also ends in `-ld.bfd`. Previously a caller chose an eight-way grammar, three booleans and an optional boolean independently, giving 192 syntactically possible combinations. Tests call the same typed parser entry point as normal invocations.

One Kani check considers all 169 ordered pairs of parser modes. It checks the grammar and all four derived policy decisions against their expected values and checks that distinct modes have distinguishable observations. A second check calls the production constructor with an unnamed program and a 32- or 64-bit configured GNU PE target. Reversing the 32-bit table projection in a disposable checkout failed both the pairwise distinction and the expected-width assertion. The executable-name matrix constructs each of the 13 modes through the production entry point. It includes target-prefixed names, an attached BFD suffix and a mixed LLVM/BFD alias.

The selector proofs start from the typed program grammar. The two histories use four or five raw words, including an output operand that can hide a later `-m`. Both use production selector precedence and grammar transitions. The proofs of these histories use bounded models for lexical arity and joined selectors. An exhaustive Rust test compares both models with their production classifiers. It checks all 168 combinations of four reachable grammars, six raw words and seven lookaheads (each word plus end of input), and every head that can reach the joined-selector classifier. Symbolic execution of the spelling tables inside a five-word history exceeded the Cloud worker’s memory. Platform path parsing and arbitrary executable names are outside those two histories.

The link survey makes 346 comparisons with GNU ld and exercises 79 LLVM ELF and MinGW invocations across the reference and Bald drivers. It compares the pinned LLVM reference with a named, target-prefixed and explicitly selected Bald LLVM driver. The first separate selector chooses ELF or MinGW. In MinGW a later PE selector can still change the requested machine. The survey checks PE32, PE32+, ELF64 and machine-mismatch diagnostics, including a target-prefixed executable with an implicit PE default and a joined selector. Successful cases read the format and machine from the image. Failed cases require the relevant first diagnostic and absence of an output. LLVM and Bald may additionally report different later diagnostics.

On the x86-64 Cloud build, `ParserDriver` occupies two bytes. Resolving it adds no allocation. The optimized startup scan used 0.04% to 0.07% fewer guest instructions on short invocations and 0.71% to 4.31% fewer on 64 repeated groups. The six cases were conventional ld, BFD, MinGW, COFF, Mach-O and Wasm. Counts are medians of three alternating Callgrind pairs against the preceding production revision.

Eight complete single-object links produced byte-identical output before and after the change. Median guest instructions changed by −0.093% for automatic ELF, −0.162% for GNU ELF, −0.030% for LLVM ELF, −0.340% for GNU PE, −0.132% for MinGW, −0.064% for COFF, −0.153% for Mach-O and −0.002% for Wasm. The comparison used x86-64 Cloud release builds built with `--no-default-features` and `CARGO_PROFILE_RELEASE_LTO=false`, one host CPU, caching disabled and three alternating pairs. These numbers measure guest instructions on small links.


```sh
cargo kani --tests -p bald-args-pe-gnu --harness distinct_native_parser_modes_preserve_their_distinguishing_choices --harness automatic_parser_keeps_the_configured_gnu_option_table
cargo kani --tests -Z stubbing -p bald-driver-options --harness pe_emulation_switches_grammar_only_for_eligible_programs
cargo kani --tests -Z stubbing -p bald-driver-options --harness visible_conflicting_selectors_choose_in_driver_order --harness only_an_owned_selector_can_change_the_pe_option_table --harness a_later_visible_selector_changes_the_pe_option_table
cargo test --locked -p bald-args-pe-gnu --test parser_driver
cargo test --locked -p bald-driver-options --test ownership_proofs
python3 scripts/verify-pe-image-base.py --linker target/release/bald
python3 scripts/verify-cli-auto-handoff.py --linker target/release/bald
```

## ELF script and archive search order

With `bald -o -Lz -T select.ld entry.o -lpick -L a -Lb`, a file named `select.ld` in directory `a` or `b` could be missing from the automatic driver's lookup. A direct comparison exposed this disagreement. Named Bald and pinned LLVM LLD 23.1.5 both selected the script. GNU BFD reads explicit command scripts with the directories already parsed.

`ParserDriver` selects one of three search policies. The ELF LLVM grammar and MinGW collect directories before semantic parsing, as before. The automatic native and conventional ld grammars collect them on the first explicit command script and reuse that list for later scripts. The other native parser modes use their already-parsed directories. The extra directories are available during the script read, including INCLUDE. On return, each command-line directory retains its position and multiplicity. A parser regression checks a nested INCLUDE, repeated `-L` values and a script SEARCH_DIR recorded for replay.

Kani checked all 13 representable native parser modes, the selected policy, and the number of collections on two calls with an empty directory vector (unwind four). A mutation restoring the old parsed-only rule for the automatic and conventional modes failed the policy assertion. A separate scanner proof checks whether `-Lghost` is the operand of `-o` or `-L`. The shared library search proof checks two directories and all 64 availability combinations across static, dynamic and exact-name lookup. It also checks that each miss is visited in order and probing stops at the first hit.

The reference matrix has 120 command lines per driver. Two directories independently contain the script, the archive, both or neither, excluding the case where neither file exists anywhere. Both directory orders, early and late placement, and both output names (`-Lz` and `--`) are covered. A third directory always holds decoys. Successful x86-64 Linux executables encode the chosen script and archive independently in the exit status. Failures must name the missing script or library and leave the output absent. Pinned LLD, named Bald and automatic Bald passed all 360 invocations. Five-word combined scans were checked by ordinary tests. An attempt to symbolically execute all of the sparse scanner's nested loops for those histories exceeded Cloud worker memory. Non-UTF-8 paths, additional directory sources and arbitrary script contents are outside this matrix.

Optimized whole-link Callgrind runs compared production `a8d3d56b4e` with its parent on one CPU. All twelve successful links produced the same bytes across three alternating pairs. The eight ordinary links ranged from −0.047% to +0.012% guest instructions. One automatic script link used 5.94% fewer instructions, and the named ELF script link changed by +0.011%. With 32 directory flags the automatic link used 49.57% fewer instructions without a script and 48.52% fewer with a script following an earlier directory. The GNU-compatible parser can bypass the full long-name lookup for an attached uppercase `-L` outside the PE grammar. A drift test checks the GNU catalog for a conflicting prefix. Both release builds used disabled default features and profile LTO, with caching and forking disabled. These results measure instructions on the stated fixtures.

## GNU ELF emulation before information requests

GNU ld 2.44 checks its final emulation before printing the version. With `-m wrong -melf_x86_64 --version`, the final selector wins. With `--version -m`, the missing operand wins. Before the fix, Bald rejected the first command and printed the version for the second. A second comparison exposed Bald rejecting ELF links containing GNU's historic CPU hints, including `-m486` and `-mips64r6`. The separate spelling `-m 486` still requests an emulation named `486`.

The PE grammar selector and GNU diagnostic scan now classify borrowed argument groups through `EmulationOption`. An absent switch leaves the configured default available. A present switch has either a borrowed name (including an empty string) or a missing operand. The GNU scan ends after the last candidate and its possible operand. Its classifier builds the recognized one-dash `-m` spellings and GNU prefixes from the parser catalogs. For example, `-map-w` abbreviates a GNU long option and `-mri-script` is a joined emulation. The sixteen CPU hints come from binutils' `get_emulation`. [GNU ld 2.44 source](https://github.com/RTEMS/sourceware-mirror-binutils-gdb/blob/binutils-2_44/ld/ldmain.c)

Bald preserves operand ownership. For `-o -mwrong`, `-mwrong` is the output filename. GNU ld's preliminary raw scan reads even output operands as emulations. The reference link therefore uses `./-mwrong` for the same file. Each successful link checks the ELF type and executes the image. The survey separately checks the exit status, first diagnostic or GNU version banner, and both named and explicit Bald drivers.

The 310 emulation invocations include 48 complete links that cross both spelling forms, valid and invalid first and last selectors, and an invalid configured default. A valid winner produces a runnable x86-64 image returning 19. An invalid winner reports its own name and preserves a pre-existing output byte for byte. The remaining invocations cover information requests, historic CPU hints and option-shaped output paths.

The selector proofs vary the winner across a four-word history, and check the difference between a final missing operand and an empty operand. The bounded lexical models are checked against the actual operand-count and joined classifiers for all 56 combinations of seven words and eight lookaheads. A separate exhaustive Rust test calls the production scan on all 111,111 command lines of up to five words over ten spellings, including the terminator, a CPU hint and both output-option spellings. Two Kani properties exercise the production lexical classifiers with one arbitrary ASCII byte following `-mips32r`, `-mips64r`, or `-ma`. The reference survey covers all sixteen complete historic spellings. The semantic parser skips the full GNU abbreviation search for a recognized joined selector without an equals sign when the PE table is inactive. A drift check compares that shortcut with the full resolver for every prefix of every m-prefixed option in both GNU catalog tables, with both RISC-V settings. A mutation that dropped GNU joined selectors failed the winning-operand identity assertion.

```sh
cargo kani --tests -Z stubbing -p bald-driver-options --harness gnu_last_emulation_uses_a_joined_value_only_when_its_word_is_visible --harness gnu_output_operand_cannot_replace_an_earlier_emulation --harness gnu_missing_selector_is_distinct_from_an_empty_name --harness gnu_mips_revision_hints_leave_other_joined_selectors_available --harness gnu_map_and_max_prefixes_precede_the_joined_emulation_value
cargo test --locked -p bald-driver-options --test gnu_emulation
python3 scripts/verify-gnu-optional-operands.py --linker target/release/bald
```

Twelve small complete links produced byte-identical outputs against the previous production revision. Across three alternating pairs of optimized Callgrind runs, the eight ordinary links ranged from −0.001% to +0.050% guest instructions. A GNU ELF link with one joined selector used 2.55% fewer instructions. With 32 repeated joined selectors it used 47.16% fewer. The 32 separate selectors and an early selector followed by 64 search directories changed by −0.484% and −0.838%, respectively. Each pair used the same CPU, release profile, disabled default features and Cargo profile LTO, disabled caching, fixed SOURCE_DATE_EPOCH and no forking. The ELF object defines a single function named entry. The base GNU command is `ld.bfd --no-fork -e entry elf.o -o out`, and each stress case inserts the selectors and any `-L.` options immediately after `--no-fork`. The other ordinary links cover automatic ELF, LLVM ELF, GNU PE, MinGW, COFF, Mach-O and Wasm. Bare-metal elapsed time was outside this comparison.

## GNU PE emulation, image base and error order

GNU ld 2.44 accepts a bare `--enable-auto-image-base` for both x86 PE emulations. Only i386pe accepts an attached starting address. A reference link first exposed Bald accepting the attached value for i386pep. A second comparison found that Bald could print help after an earlier incompatible high-entropy switch. With a known target, GNU rejects the first incompatible spelling before reading input files or processing a later help request. An earlier help or version request exits successfully.

A Kani harness on the pre-fix production diagnostic state failed to retain the seeded option for PE32+. On the correction it checks both widths and every two-request history over six spellings, including an empty seed, a nonempty seed, bare enable, disable and two other width-dependent switches. When the target is known, rejection returns the original string and the deferred state stays empty. For inferred targets, each width retains its first incompatible spelling through the second request. Kani checked 406 properties with five unreachable and reached both cover probes. This proof starts after canonicalization.

The selector harness varies two explicit x86 emulations and whether the second separate `-m` token belongs to `-o`. It checks the spelling returned by the production selector for the winning option. The fixture uses the automatic program grammar and models the operand counts and absence of joined selectors for its fixed vocabulary. The native driver selection checks above exercise those lexical models against production. The reference survey exercises the full grammar including joined selectors.

The survey makes 346 comparisons with BFD. It crosses explicit, seeded, disabled and default bases with EXE and DLL output. It reads the PE32 or PE32+ image base for successful links. It also checks error identity, missing inputs, help and version order, target-prefixed driver defaults, and `LDEMULATION` overrides. Joined library names that look like PE switches are covered below.

Three alternating Callgrind pairs compared optimized public parsers built from the same checkout before and after the change. Each invocation parses one command 100 times. Median guest instructions changed by +0.10% for ordinary GNU ELF, +0.12% for LLVM ELF, +0.07% for implicit x64 PE, +0.23% for a seeded i386 DLL and +0.11% for LLVM MinGW. The 64-switch DLL case changed by +0.17% and alternating PE selectors by −0.08%. These measurements cover parsing on the Cloud host.

```sh
cargo kani --tests -p bald-args-pe --harness first_incompatible_gnu_pe_spelling_depends_on_the_selected_emulation
cargo kani --tests -Z stubbing -p bald-driver-options --harness only_an_owned_selector_can_change_the_pe_option_table
cargo test -p bald-args --test arguments -- pe_numeric_policies
python3 scripts/verify-pe-image-base.py --linker target/debug/bald
```

## Joined PE library names

GNU ld 2.44 and pinned LLVM MinGW extract `libarge-address-aware.a` for `-large-address-aware`. Bald's GNU PE driver previously interpreted the word as a header switch, leaving a required definition unresolved. Bald's LLVM MinGW driver also interpreted `-leading-underscore` as a switch. Production commit `17d5693da2` handles a joined library before splitting on equals or rewriting long options. GNU PE retains the existing targeted diagnostics for ambiguous spellings such as `-library` and `-library-path`. LLVM MinGW follows the short-match decision from its option table.

Kani checks the production library classifier for every valid UTF-8 suffix of zero through eight bytes, both results of short-option matching, and GNU PE, LLVM MinGW and COFF. A successful classification returns the original suffix slice, including an equals sign anywhere in the name. The proof takes the table match as input. Requiring a short match in GNU PE made the library-presence assertion fail.

A combined Kani run over the full scanner cursor and symbolic names exceeded the local resource bound. The smaller harness checks production operand counts for `-l` and `-lfoo` when the next word is either `-m` or `--`. Only the bare spelling claims that word. Extending the arity harness to an arbitrary four-byte suffix also exceeded the local timeout. The ordinary cursor test separately checks five option heads followed by either `-m` or `--` for both grammars, including the word after each group.

The survey makes 228 checks with both x86 PE widths, GNU ld and LLVM, and named and generic Bald invocations. Each fixture contains two search directories with different definitions of the same entry symbol. The survey decodes the selected definition's immediate value from the PE entry point and checks the large-address-aware characteristic against the reference. It reverses directory order, uses both joined and separate operands for six archive names, and checks missing-library diagnostics, output operands and the double-dash PE32 header switch.

Three alternating Callgrind pairs compared optimized public parsers, each parsing its command 100 times. The PE workloads with 30 library requests used 78.91% fewer guest instructions for GNU and 51.94% fewer for LLVM. Ordinary ELF and PE cases ranged from −0.001% to +0.076%. An LLVM ELF command with 24 library requests used 0.53% more. These are parser instruction counts on the Cloud host.

```sh
cargo test --locked -p bald-args --test option_operands
cargo test --locked -p bald-driver-options --test library_path_roles
python3 scripts/verify-pe-library-operands.py --linker target/debug/bald
```

## PE dependent DLL load flags

The COFF driver accepts `/dependentloadflag:<value>`. LLVM MinGW accepts joined and separate values for `--dependent-load-flag`. The last valid request wins. A final zero clears the override and keeps the object’s original two bytes. Only a nonzero override requires a usable load configuration. A bare or empty COFF value reports `/dependentloadflag: no argument specified`, including when a valid occurrence follows it.

The writer harness checks PE32 and PE32+ with arbitrary contents of an 84-byte buffer, every accessible length from zero to 84, every 16-bit request, and an absent configuration or one beginning at offset three. The size word, original flags and surrounding bytes are unconstrained. A symbolic byte index checks that only the two little-endian flag bytes can change, and only when both the declared and physical sizes reach the field. The harness checks the warning reason for each other outcome. Zero normalizes to an absent request through the same standard-library type used by the parser. The link survey covers the wiring from actual argv to the writer. Changing the writer to use big endian made Kani fail the byte assertion. All three coverage probes were reached, including a physically truncated field whose declared size is sufficient.

The survey makes 750 links across pinned LLD, named Bald and automatic COFF or explicitly selected LLVM MinGW. It varies PE32 and PE32+, a missing configuration, a size one byte short, the exact field boundary, and two bytes beyond it. Thirteen option histories per fixture compare the load-directory size, both neighboring sentinel bytes, the original or overridden value, and every warning. COFF checks also exercise all eight inventoried bare and joined aliases, missing operands, 16-bit overflow, and invalid occurrences before and after valid ones. With a missing or short configuration, `/WX` rejects an active override and publishes an image after a final zero clears it. Twelve further incremental Bald links check both widths, an input edit that changes the object field, a patch write, and an unchanged link. The corrected binary preserves the edited object value when the last request is zero.

The reference first exposed an unwanted warning on a final zero and different wording for an empty value. With the zero-warning rule added, Kani failed the previous writer’s warning assertion. The fix carries an optional nonzero 16-bit value through parsing, output policy and the incremental snapshot. A legacy snapshot that stored an explicit zero requires a clean link because its cached output or warning may already reflect the old behavior.

An optimized parser benchmark ran 4,000 mixed switches per process in three alternating Callgrind pairs. The parent executed 5,077,480 guest instructions and the fix executed 5,077,477 in every pair. Three pairs of complete debug-build PE links with one pinned worker changed median guest instructions by +0.0012% when omitted, +0.0007% when set and −0.010% when cleared. Images were byte-identical across each pair. With unrestricted workers, the corresponding medians differed by +7.15%, +5.58% and −4.40%, with substantial variation even on the same binary. These Cloud samples leave parallel wall-clock performance unresolved.

```sh
python3 scripts/kani.py bald-pe-write-headers
python3 scripts/verify-pe-dependent-load-flags.py --linker target/debug/bald
```

## COFF extended DLL characteristics and hot-patch padding

The parser and output plan carry a private 32-bit mask whose setters accept only the four named extended flags. The writer supplies the independent base CET switch when it constructs the debug record. This prevents an extended switch from claiming the CET bit or setting reserved bits. The same type checks the six-byte function padding requirement during backend validation.

Kani seeds all sixteen combinations of the four switches through the public setter and applies any one switch with either value. It compares the encoded word with the PE bit assignments for both base CET settings and checks padding acceptance for every 32-bit byte count. The resulting state must also equal a fresh state built from the expected choices. This equality and the empty-state check establish the update rule across any finite sequence of typed switches. The verifier ran for 14.3 seconds and reached all four coverage probes with unwind five. Toggling a cleared bit in a temporary mutation made an explicit sequence of clears disagree with the empty state. Changing the padding test to require seven bytes failed the acceptance assertion at six. This proof starts with decoded switches and resolved padding.

The survey links i386 and AMD64 objects with pinned lld-link and Bald. It builds every subset of all five flags and clears each flag in turn, then checks repeated numeric padding, architecture-default padding, and enabling and disabling hot-patch compatibility. It reads PE debug-directory entry type 20, requires its four-byte payload to agree at the file offset and RVA, and checks that clearing the final bit removes the entry. Separate cases place it alongside other debug records or in a separate debug section. Each inventoried alias runs in uppercase on pinned, named and explicitly selected lld-link. Automatic Bald runs the canonical histories. A rejection must give the expected padding diagnostic and leave no image.

Across 1,500 links, Bald and the pinned reference agreed on the expected record or diagnostic. The optimized public parser benchmark took 9,157,889 guest instructions before the change and 9,157,891 after for 8,000 mixed extended switches. Each of the three CPU-pinned Callgrind pairs gave those counts. The 2,000-switch unrelated control also differed by two instructions. Four whole-link AMD64 cases omitted the switches, applied active protection, added a build ID, or cleared protection before writing. The median guest-instruction changes on the optimized standalone linker were +0.00000%, +0.00050%, +0.00000%, +0.00000%, respectively (one worker, LTO disabled in the Rust build). The corresponding debug-build changes were +0.04018%, +0.03964%, +0.03826%, +0.04038%. Each case produced byte-identical images across its before/after pairs.

```sh
cargo kani --tests -Z stubbing -p bald-pe-write-types --harness every_extended_switch_preserves_the_other_pe_debug_bits
python3 scripts/verify-pe-extended-characteristics.py --linker target/release/bald
```

## PE base relocations and image protection

The GNU PE emulation inventory covers 71 names and the number of following operands they own. The LLVM MinGW inventory groups 311 spellings into 86 families, including four spellings of two Bald-specific aliases. The COFF effect inventory assigns all 900 rows of the pinned lld-link table to 117 families. Three additional families cover IFC debug records, CLR compatibility switches and Windows metadata. The IFC parser test checks the literal `/ifcdebugrecords:no`, both switch orders and the joined `/ifcmap:` path. The COFF drift test reconstructs exact spellings and operand forms, including literal colon values, joined arguments, the four slash-option prefixes and the double-dash options. It separately checks the names of Bald's extra slash handlers. An inventory entry records where a spelling belongs. Semantic evidence for this group follows below.

Kani checks the GNU PE handler's initial defaults and one transition from **every** previous combination of relocation, dynamic-base, high-entropy and NX settings. Switching off relocations must clear dynamic base and high entropy. Switching high entropy back on must restore both prerequisites. NX must survive either change. This step composes for any finite history of the eleven spellings in the harness. Removing the relocation update from the real high-entropy handler in a disposable build made Kani fail the relocation assertion.

For COFF, a second Kani proof takes every previous combination of fixed and dynamic-base state through the real slash handler. Each of its four switches changes only its own field. An ordinary test exhausts all 24 transitions through the full finalizer. It checks the exact conflict diagnostic when fixed and explicitly dynamic, and acceptance of an omitted dynamic base. A separate Kani harness calls the complete production finalizer with both ordering lists populated. It checks all six pairs of fixed and dynamic-base requests. Each pair must reject with the exact bytes of the higher-priority diagnostic, keep both relocation requests intact and retain the inferred COFF personality. One ordering symbol, one call-graph edge, an explicit EXE output and otherwise default settings bound the fixture. The unwind bound is six. Host backtraces are disabled. Formatting a dynamic diagnostic, deriving a side-output path or enumerating a directory would fail the proof. A disposable mutation that delayed the relocation check only when both ordering lists were populated failed the diagnostic-length assertion. The Kani attempt on the separate success path with both lists empty exceeded 8 GB during solver conversion. The ordinary transition test and the reference links exercise successful finalization.

A third Kani harness calls the actual backend option conversion and header writer, then inspects the emitted bytes. It covers PE32 and PE32+, each with the GNU or LLVM DOS stub. Relocations-stripped, DLL, dynamic base, high entropy, NX, guard CF and no-SEH are independent symbolic choices. Other DLL-characteristic bits must survive intact. For every 32-bit RVA and size it checks the correct relocation-directory slot for the header width, including an empty directory. The buffer is 512 zeroed bytes with no sections, default alignments and no other directories. This isolates the writer from section layout and relocation construction. Loop unwinding is six. Host backtraces are disabled, and entering diagnostic formatting or error translation fails the proof. Both coverage assertions were reached. Moving the relocation directory to the adjacent slot in a disposable writer made Kani fail both the RVA assertion and the size assertion.

The image survey compares GNU PE with binutils ld, LLVM MinGW with pinned ld.lld, and COFF with pinned lld-link. Its object contains an absolute pointer that requires a base relocation. It checks the presence of an actual relocation directory, four header flags, image bitness and EXE versus DLL. It also checks that a conflicting COFF command fails with the expected diagnostic and leaves no image. The 2,596 comparisons cover x86 and x86-64, single switches, all ordered pairs in each applicable vocabulary, selected three-switch histories, and explicit COFF switches forwarded through LLVM MinGW with joined or separate `--Xlink`. Both named and automatic drivers run the ordinary GNU PE and COFF cases. LLVM MinGW runs under its named and explicit personalities. The LLVM question-mark spellings run under the named and explicit COFF drivers. Where a reference lacks a Bald negative alias, the reference receives its equivalent disable spelling. High entropy on GNU PE32 is outside the successful-link matrix. A separate reference check found that Bald lost the spelling of a rejected negative option on that target. The correction is [PR #24](https://github.com/kevinheavey/bald/pull/24).

For diagnostic priority, the survey runs all 65 ordered subsets of `/FIXED`, `/DYNAMICBASE`, `/ORDER` and `/CALL-GRAPH-ORDERING-FILE`, plus eight histories that reset earlier relocation requests. Both named and automatic Bald match pinned lld-link in all 146 comparisons on the corrected binary. If both conflicts apply, the relocation conflict wins. If a later switch clears it, the ordering conflict can surface. On failure the survey checks the sole diagnostic line and absence of an image. On success it compares the PE headers.

On verification commit 959f648bca, 40 of the 2,596 comparisons exposed the LLVM MinGW precedence bug. Re-enabling relocations after disabling them left ASLR off, while requesting dynamic base after disabling relocations restored both in error. All 2,596 comparisons passed with the standalone PE binary built from the production correction. The survey retains the LLVM expectations on the verification branch. [PR #25](https://github.com/kevinheavey/bald/pull/25)

```sh
cargo test --locked -p bald-driver-options --test coff_effects --test inventory
cargo test --locked -p bald-args-pe-options --test relocation_policy
cargo kani --tests -p bald-args-pe-options --harness coff_fixed_and_dynamicbase_replace_only_their_own_option
cargo kani --tests -Z stubbing -p bald-args-pe-options --harness relocation_conflict_precedes_incompatible_ordering_requests
cargo kani --tests -p bald-args-pe-gnu --harness gnu_pe_relocation_defaults_and_dependency_step
cargo kani --tests -Z stubbing -p bald-pe-write-headers --harness pe_protection_options_survive_header_encoding
python3 scripts/verify-pe-relocation-options.py --linker target/release/bald --gnu-ld ld.bfd
```

The reference GNU linker must support both i386pe and i386pep. These image comparisons use concrete objects and histories. The option proofs cover the named production handlers.

## Mach-O deployment targets and architecture selection

The platform resolver must retain a separate minimum OS and SDK for macOS and Mac Catalyst when both are requested in one image. Kani starts from every valid empty, single-platform or paired state, with arbitrary 32-bit version words and platform IDs. It checks whether the next `-platform_version` succeeds, that macOS becomes primary in either order, that updating one platform preserves the other's values, and that a separate SDK override rules out pairing. This induction covers finite successful histories and the first rejected transition. It starts after deployment-version text has been parsed. The harness substitutes disabled host backtraces for backtrace capture.

In a disposable copy, assigning the incoming macOS version to both platforms when macOS came second failed the Kani assertion on the retained Catalyst tuple. The image survey checks every one-, two- and three-request history over four distinct version tuples. It reads every `LC_BUILD_VERSION` and its order in 1,008 arm64 and x86-64 dylibs and bundles produced by pinned ld64.lld, named Bald and automatic Bald. Another 30 links check rejected platform combinations and absence of output. With three distinct platforms, LLD reports the count and Bald reports the first incompatible pair. Apple ld64's separate SDK override policy is covered by the Bald checks. LLVM ld64.lld ignores that switch with a warning.

Two Kani harnesses call the production universal-slice selector with no subtype or any of the 2³² explicit subtype words. A three-entry FAT32 file places Haswell before baseline x86-64. A three-entry FAT64 file places baseline arm64 before arm64e. Both begin with the wrong CPU, tag the stored subtypes with capability bits and use a different payload byte for each slice. The proofs check the exact payload for the default, an explicit matching subtype and fallback to the first matching CPU for an unknown subtype. The table order, offsets and lengths are fixed. The requested capability bits are unconstrained. Formatted diagnostics fail the harness, host backtraces are disabled and the unwind bound is five. All six coverage assertions were reached. In a disposable build, comparing a stored subtype without masking its capability bits made the arm64e payload assertion fail.

The architecture survey covers all 16 ordered pairs of `-arch` over x86-64, Haswell, arm64 and arm64e. A universal object or archive sits between the requests. Each file contains either all four slices or only the two baselines. Across 192 links the checks read the output CPU and subtype and use a unique defined symbol to identify the selected slice. The last request controls Bald's output subtype. Bald prefers that specialized input when present and falls back to the matching baseline when absent. On these fixtures pinned ld64.lld chooses the baseline input and stamps the baseline subtype even for specialized requests.

```sh
cargo kani --tests -Z stubbing -p bald-args-macho --harness explicit_platform_versions_preserve_the_last_request_for_each_allowed_platform
cargo kani --tests -Z stubbing -p bald-macho-fat --harness fat32_prefers_the_requested_intel_subtype --harness fat64_prefers_the_requested_apple_subtype
python3 scripts/verify-macho-platform-versions.py --linker target/release/bald
```

## Mach-O namespace and undefined symbols

Kani checks the default Mach-O namespace and undefined treatment, then starts the production option handler with either namespace and any of the four previous treatments. A namespace switch must leave the treatment and the following word untouched. Either spelling accepted by the handler for a treatment request must consume exactly its value, replace the treatment and preserve the namespace. All choices must succeed without warnings. The default and this single-step property cover finite histories over these switches and valid treatment values. Raw driver spelling normalization is outside the harness. The harness rejects dynamic formatting on these successful paths, disables host backtraces and uses an unwind bound of 24. Both coverage probes were reached. In a disposable checkout, making `-twolevel_namespace` also reset the treatment to `error` failed precisely the assertion that the previous treatment survives.

The namespace survey links arm64 dylibs with two relocations to the same symbol. One fixture supplies a definition and the other requires a runtime import. It varies the final namespace, undefined treatment, explicit `-U` exemption and fatal-warning policy. It checks the exit status, output presence, warning count, `MH_TWOLEVEL`, `MH_NOUNDEFS`, and the symbol's kind and library ordinal. In both namespaces, an unresolved dynamic import must have ordinal FE. With a flat namespace and zero imports, Bald sets `MH_NOUNDEFS` and pinned ld64.lld clears it on these fixtures.

The automatic driver's GNU spelling `-undefined SYMBOL` also forces an undefined root. With `-undefined nonsense` on the Mach-O fixture, the named driver warned about an unknown treatment and reverted to `error`. The automatic driver treated `nonsense` as a symbol root. The precedence proof and reference matrix use the four recognized treatments. They leave this spelling ambiguity open.

The 1,896 treatment comparisons cover every history of up to two switches from the six named namespace and treatment choices, plus 36 three-switch histories. Another 432 links check which error family is reported first for incompatible namespace, version and export-list requests. Each case runs through automatic Bald, named Bald and pinned ld64.lld. LLVM sometimes emits further errors after the first one. The survey checks the first family in this matrix.

A second Kani harness runs the production configuration validator over both symbol-list presences, both version presences with arbitrary 32-bit values, both namespaces, the four undefined treatments and all combinations of the shared and bundle flags. It checks acceptance and every byte of the first diagnostic, including whether the rejected treatment is named `warning` or `suppress`. For an interpolated diagnostic it passes the production format arguments to the standard formatter with a writer that records total length and the byte at an arbitrary position. Only after comparing both with the matching literal does the model return a string. Debug formatting is rejected, host backtraces are disabled and the unwind bound is five. Pinned reference links established the expected priority. The original ordering failed in Kani. With the correction Kani reported zero failures in 31,188 checks and reached all four coverage probes.

On the original binary 104 of 2,328 links disagreed with the expected outcome. Object references under `-undefined warning` could produce no warning, and enabling fatal warnings could still create the image. Competing configuration errors could also hide the namespace diagnostic. The corrected binary passed all 2,328 links. Separate live-link checks exercised a dylib provider, dead stripping, a missing explicit export and replay of cached warnings. [Production fix #33](https://github.com/kevinheavey/bald/pull/33)

The dylib-version argument survey now exercises malformed replacements before this validator runs. The separate [dylib-version results](#mach-o-dylib-version-replacement) cover both fields, their aliases and the information path.

```sh
cargo kani --tests -Z stubbing -p bald-args-parse-macho --harness a_namespace_or_treatment_switch_preserves_the_other_request
cargo kani --tests -Z stubbing -p bald-macho-driver-ld64 --harness namespace_validation_prioritizes_undefined_treatment_then_versions_then_exports
python3 scripts/verify-macho-namespace.py --linker target/release/bald
```

## Native spelling and operand-form coverage

Each spelling below belongs to a named option family. The drift tests compare the exact spelling and operand form against the driver's grammar. Compatibility-only and rejected options remain in the inventory because they also participate in command-line recognition.

| Vocabulary | Inventory units | Families | What the test preserves |
| --- | ---: | ---: | --- |
| LLVM ELF | 657 spellings | 72 | Exact dash prefixes, joined variants including literal plugin suboptions, and operand form |
| GNU ELF | 228 long names | 63 | GNU dash rules and required, optional or absent arguments |
| Mach-O | 387 spellings | 85 | Exact names and operand forms, including options that own two, three or four following words |
| LLVM COFF | 900 pinned spellings and 12 Bald extension forms | 120 | Slash and dash variants, colon values, and separate Bald extensions |
| LLVM MinGW | 311 spellings | 86 | Exact names, including Bald aliases, and operand forms |
| GNU PE emulation | 71 names | 40 | Option names and whether a following operand is required |
| Wasm | 218 named spellings | 89 | One primary effect for each spelling in the independent token-role inventory |

Run `python3 scripts/check-cli-proof-coverage.py` for current per-driver family counts and their total. A family can occur under more than one driver or contain several value-dependent effects, including ELF’s `-z` keywords. The shared native scanner also checks 404 extra words and spelling prefixes from parser sources against their reviewed per-personality operand counts. A source prefix can stand for many concrete words. The table counts grammar spellings and does not measure the fraction of backend behavior proved.

Changing `-platform_version` from three following operands to two in a scratch grammar failed the Mach-O drift test. Two other scratch mutations changed LLVM ELF's joined ThinLTO index-only operand to separate and made GNU ELF's optional `--unique` argument required. The respective vocabulary tests rejected both. A separate test calls both production Mach-O compatibility handlers for every table entry. Whenever either handler claims an ignored option, its consumed word count must match the grammar. It also checks that the five obsolete short names handed back to the GNU parser outside ld64 syntax are exactly `-A`, `-X`, `-Y`, `-b` and `-m`.

```sh
cargo test --locked -p bald-driver-options --test coff_effects --test inventory
cargo test --locked -p bald-args-macho --test compatibility_operands
```

## Rebuilding the native option inventories

The checked-in grammar contains compatibility spellings outside the four upstream LLVM tables. Regenerating previously omitted two ELF spellings, six Mach-O spellings and four LLVM MinGW spellings. The generator now includes those extensions and preserves the order of each table. With the four `Options.td` files from the revision in the table headers, named `ELF.td`, `COFF.td`, `MachO.td` and `MinGW.td`, the following checks all four tables without rewriting them.

```sh
python3 scripts/generate-driver-option-schema.py --source-dir "$llvm_option_sources" --llvm-include "$llvm_include" --check
```

Regeneration produced byte-identical ELF (657 rows), Mach-O (387), COFF (900) and LLVM MinGW (311) tables. Deleting a MinGW compatibility alias in a scratch copy made the check fail. This checks spellings and argument forms. The per-family proofs and reference links above establish behavior for their stated inputs.

For all four LLVM grammars, `--check` follows the pinned TableGen alias edges and alternate prefixes and compares them with the reviewed families above. Its initial ELF and Mach-O run identified seven spellings in the existing inventory whose families disagreed with their alias targets. The ELF plugin spellings for ThinLTO jobs, saved temporaries and time traces now share their targets’ families. Mach-O `-multi_module` shares interposition with `-interposable`. The Rust tests continue to check every spelling and operand count. In scratch copies, redirecting the upstream `--output=` alias to `entry` failed the generator check, and changing Mach-O `-alias` from two operands to four failed the Rust test. These checks establish alias-family agreement and operand ownership. Each family's behavior still needs its own evidence.

Ordinary Cargo tests check the reviewed family of every spelling in the 205 ELF, 22 Mach-O, 220 COFF and 107 MinGW groups with multiple spellings. The two Windows grammars add 894 and 288 spellings respectively to this check. COFF comparison uses the same case-insensitive spelling convention as its table. The fixtures cover upstream alias groups. The spelling inventories also cover Bald extensions. Moving only Mach-O `-multi_module` back to the legacy module family failed the ordinary Cargo test. Retargeting COFF `/disallowlib:` to the output filename or MinGW `--dll` to strip-all failed the generator’s family check.

Nine pinned TableGen records supply fixed operands. The generator records each alias and its expanded argument. Changing the operand of `/swaprun:cd` to `net` changes this fixture even though its family and arity stay the same. A parser test compares all 16 spellings with their expansions alone, before a competing setter, and after it. It checks the affected ELF build ID, call-graph ordering, POWER10 stub and diagnostic color policies, Mach-O ICF and deduplication, and both PE swap bits. This test ends at parsed state. The native image checks below reach symbol addresses and header bits.

```sh
cargo test --locked -p bald-driver-options --test llvm_aliases --test coff_effects
cargo test --locked -p bald-args --test llvm_fixed_aliases
```

## Automatic backend selection

Eighty links exercise ELF, PE/COFF, Mach-O and Wasm through the universal binary. Each uses an extensionless object or one bearing another format's suffix. Five output names look like selectors or a terminator. The object appears on either side of the output option. The survey verifies that the requested literal output exists and reads its file header to check the resulting format and architecture where encoded. A Mach-O object alone must reach the Darwin deployment-target diagnostic. Successful Mach-O links supply the required platform and use static output. Twelve further links check an empty archive on either side of a loose object and a single-member archive as the sole input. The archive-only Mach-O case specifies arm64. With an arm64-only archive and no architecture option, Bald on this x86-64 host reported a missing entry. The explicit architecture selected the member. This survey leaves architecture inference from archives open.

The mixed-format survey pairs each of the four loose object formats with an archive from each format. The single archive member defines an unreferenced symbol. Both input orders run with zero or sixteen preceding empty archives, placing the real object on either side of the native detector's sixteen-input serial prefix. Across 64 combinations Bald's automatic driver emits the loose object's format and each pinned format-specific reference emits the same format. The check reads each image header.

A second matrix follows a required archive member through extraction. A loose entry function calls `payload`. A regular or thin archive contains its definition. An unrelated archive from each of the four formats appears before or after the loose object, with zero or sixteen empty archives first. The compatible member produces a final image of the loose object's format. Replacing it with a member that also defines `clash` causes a duplicate-definition diagnostic naming that symbol and leaves no output. These two outcomes distinguish extraction from silently ignoring the archive. All 512 links passed across the automatic driver and the four pinned format-specific references, including 256 expected rejections. The required archive follows its caller and matches its format in every case.

Kani checks three direct inputs in the serial detector. A regular or thin archive occupies any of the three positions. The two loose objects independently have ELF, Mach-O, COFF or Wasm headers, and the first can be marked binary. The first eligible loose object must determine the backend even when the other has a different format. Only an ELF winner returns x86-64 ELF architecture metadata. The proof checks the exact header-read count and fails if archive-member inspection or parallel I/O occurs. It calls the production header classifier. The fixtures provide short header bytes for extensionless paths, empty module-definition settings and no remaps. The unwind bound is twelve. Kani passed 1,239 checks and reached all three coverage probes. Allowing direct binary inputs to vote on the target failed both the selected-format and the read-count assertions.

Another 64 links pass four real object formats as raw data inside an ELF relocatable link. The scoped file can precede or follow the actual ELF object. The survey varies separate and joined switches and pads the command with zero or sixteen empty archives. It extracts the output data section to check every byte, verifies the binary size symbol, and finds the loose object's function in the text section. Both the automatic driver and pinned ld.lld passed.

The error path exposed a separate dispatch bug. With a raw Wasm object followed by a real ELF object, `-b binary blob -b default elf.o --error-limit=invalid` reported an unsupported Wasm option. The initial native parse had failed on the invalid number. Its Wasm fallback inspected the raw payload a second time and let that payload select the error handler. Moving the ELF object first produced the expected number diagnostic. A reference comparison found the discrepancy on all four ELF cases with the raw file first. Production commit `6a024a972f` excludes binary scopes when the fallback gathers format evidence. Native format options still fail when a genuine Wasm input selects the Wasm driver.

A separate Kani harness checks the scope used by that fallback. It starts with a retained input and applies three symbolic format-option transitions, each followed by a distinct candidate input. It checks operand consumption, the number of retained inputs and the identity at any output index for separate, joined, repeated, missing and unrelated options. It includes a sentinel word after each supplied operand. The bound is four input identities and unwind eighteen. Kani reported zero failures in 581 checks and reached all three coverage probes. Removing the truncation at a format switch failed the retained-length assertion. The executable error-path matrix covers both input orders, two spellings, two invalid options, and ELF versus genuine Wasm inputs. It checks the first diagnostic and preservation of a previous output on all 32 invocations. All passed after the fix. Two additional Unix probes repeated the failing ELF case with a raw filename containing byte FF and both reported the invalid error limit.

The fallback also has an induction proof over command histories. Its invariant describes a retained prefix followed by zero or more pending raw inputs. From any valid prefix length, list length and mode, Kani checks one append, format option, unrelated option or end-of-input operation on the production scope. It verifies how many operand words are consumed, the new list length, and the exact boundary that determines the next operation. The default state supplies the base case. The transition proof applies after any number of switches while the input count fits in `usize`. The fixture uses a real vector of zero-sized elements so lengths up to `usize::MAX` need no allocation. It checks all valid UTF-8 option words up to 16 bytes and optional separate operands up to seven bytes with unwind 21. Kani reported zero failures in 1,140 checks and reached all six coverage probes. In a scratch build, storing the saved input count in eight bits left all 581 checks in the three-transition proof green. The induction proof failed its next-boundary assertion. Input identity is observed separately by the four-input proof above and by linked output bytes.

Thirty-two additional invocations exercise four or seventeen binary inputs across repeated and reopened scopes. They place a real ELF object between scopes and either close the last scope explicitly or leave it active at end of input. Successful automatic and reference links must retain the function and give each raw file the correct start, end, size and bytes in order. Bald uses its documented single-byte alignment and the pinned x86-64 ld.lld uses eight-byte alignment. Repeating each command with an invalid error limit selects the ELF diagnostic and preserves the entire previous output. These cases cover both normal dispatch and the fallback used after a parse error. Twelve further invocations place the decisive object last in a retained prefix of 255, 256 or 257 inputs. An object of the opposite format follows the raw scope. Both the automatic driver and the pinned reference must diagnose the invalid command for the first eligible object and preserve the previous output.

Three alternating CPU-pinned Callgrind pairs compared whole debug links against parent `6119705fcd`, with one worker, forking and incremental linking disabled. Median guest instructions changed by +0.0008% for named Wasm, +0.0050% for automatic Wasm, +0.0017% for automatic ELF and +0.0009% for automatic ELF embedding a raw Wasm object. All four outputs were byte-identical across builds. Bare-metal elapsed time remains unmeasured.

Twenty archive-only cases use an archive that defines the entry and zero, one or sixteen empty archives. With at least one empty archive first, automatic COFF and Wasm links fell back to ELF. Reversing the order succeeded. All twenty pinned format-specific links succeeded. This counterexample came from executable comparisons. The production fix advances past inconclusive archives while retaining the original path-remap positions. [PR #31](https://github.com/kevinheavey/bald/pull/31)

A Kani harness subsequently checks the production detector over every ordered pair of empty, bitcode-only, COFF and Wasm archives. The first concrete archive must determine the format. If neither is concrete, the first bitcode archive must supply the path for the ambiguity diagnostic. If both are empty, the detector must identify the first unknown path. Distinct names for both positions also check the input index passed to each header and member lookup. The harness compiles the production detection module directly and models filesystem headers, member classification and the absence of definition files for its eight one-letter names. Both inputs are direct file operands. Loose-object classification and parallel reads fail the harness. The unwind bound is ten. On the original implementation the outcome assertion failed. On the correction Kani reported zero failures in 1,075 checks and reached all three coverage probes. A disposable mutation that replaced the first bitcode path with the second failed the diagnostic-path assertion. With both production fixes the expanded Unix survey passed 212 successful Bald links, nine expected rejections and 92 pinned reference links.

Raw LLVM bitcode for each target must report an ambiguous-format diagnostic when given only a generic entry and output. Inserting a late `-flavor` must produce the ordering diagnostic first. A leading explicit flavor must successfully link each of the four bitcode files. On Unix, 24 further successful links use a non-UTF-8 input name, output name or both, with the input before or after the output option in each format. Each reads the image at the exact requested path and checks an adjacent output whose last byte differs. Those cases produced 120 successful links on Unix and nine expected rejections, including absence of output after each error. The survey also compares identical inputs named `input` and `i` followed by byte FF, with `-o -rpath` in both command lines. The four UTF-8 controls pass. On the verification base the four non-UTF-8 invocations all fail. The native argument transport combines the output operand with the next input as if it were a runtime search path. The survey retains the expected successful links and reports the four mismatches together. The universal Mach-O archives above use explicit architectures. General inference from mixed-architecture archives and other native-byte argument roles remain open. Of those roles, GNU and LLD ELF `-L` take native bytes in both the joined and separate forms. Script, version-script, dynamic-list and map file names, and other joined values, are refused by name rather than opened under their transport spelling.

Kani selects between the output names `result` and `-rpath` on the real native-word transport. In both histories `-o` owns the name, and the final input consists of the bytes 69 FF. Only the option-looking name failed the assertion that all three CLI words survive. The harness also checks their order after the internal header. It models the standard library's UTF-8 conversion for the four exact words, skips escaping for the three ordinary ASCII spellings, and gives the final byte encoder an opaque return value. The encoder must receive the original input bytes. The unwind bound is eight. The executable checks exercise the actual encodings. With the separate production correction the same Kani harness passes, and the Unix executable survey passes 128 successful links and nine expected rejections. Pinned ld.lld, ld64.lld, wasm-ld and lld-link also create the requested literal output for both filenames. The eight reference links use each driver's native output spelling. [PR #28](https://github.com/kevinheavey/bald/pull/28)

```sh
cargo kani --tests -Z stubbing -p bald-native-argv --harness native_transport_preserves_output_operand_boundaries
python3 scripts/kani.py bald-input-format bald-input-selection
python3 scripts/verify-cli-auto-handoff.py --linker target/release/bald
```

## Native response filenames and Mach-O runtime search paths

Response expansion runs before an option takes its operand. If `@list` can be opened, its words replace it even after `-force_load` or `-rpath`. Otherwise the complete spelling, including the at-sign, remains one word. Pinned reference links give the same outcomes for a Unix filename containing byte FF. An implementation that always treats this operand as a literal selects a different archive when both filenames exist.

The response matrix runs the universal binary, each named Bald driver and the corresponding pinned LLD driver. ELF, PE/COFF, Wasm and Mach-O link a good or conflicting definition through either a direct argument or a quoted reference inside another response file. Each spelling runs with its response absent, readable with a good object, or readable with a conflicting object. The literal filename exists in every case and would produce the opposite result whenever the readable response wins. Successful cases inspect the image format. Conflicting definitions must diagnose the duplicate symbol and leave no image. The Mach-O cases also force the operand explicitly and read the exact path bytes in `LC_RPATH`. On Unix filesystems accepting the native spelling this makes 204 links. The original binary disagreed on 68. Fixing expansion alone left four successfully written Mach-O images with an empty runtime search path.

```sh
python3 scripts/verify-cli-auto-handoff.py --linker target/release/bald --native-responses-only
```

The corrected binary passed all 204 cases and the existing automatic-selection survey (212 successful links, nine expected rejections and 92 reference links). The runtime-path cases read the NUL-terminated value in the emitted command. A successful exit by itself missed the empty-path bug.

At the native argument boundary, Kani supplies `-rpath` followed by either `@<FE>` or `@<FF>` to the production transport used by response expansion. Each output word must have the expected length and match at an arbitrary byte index. The header, option and response reference remain three separate words. The fixture models the operating system's UTF-8 conversion for these tokens, escaping of the plain option, the absence of a joined output prefix, and the encoder's exact input and result for the two filename roles. It fails if the joined ASCII option matcher handles the two-byte reference. Kani passed all 1,358 checks and both coverage probes at bound 12. Switching to transport for already-expanded arguments failed the three-word assertion. The executable tests exercise the unmodified encoder and tokenizers.

At the next boundary Kani checks all 128 one-byte non-UTF-8 names. The production reference decoder must return the byte following the at-sign as the filesystem lookup path and the exact, unmodified ordinary file token as the fallback. Both endpoint coverage probes passed. Kani reported zero failed checks out of 655 at bound 35. Removing the decoder's step that skips the encoded at-sign failed the lookup-path assertion.

The expansion harness runs the production expander from a single tagged span under POSIX quoting. Its filesystem model returns an empty byte vector for FE and a payload-free read error for FF. The expander observes only whether the read succeeded. Modelling that boundary avoids verifying the standard library's boxed I/O error destructor. The lookup model checks its input against the two tokens covered above. The empty decoder, tokenizer and recursive expansion check their inputs. Entering Windows quoting, native-content recursion or driver discovery fails the fixture. A readable file must contribute no words. A missing file must retain exactly the ordinary token for bytes 40 FF. All 3,050 checks and both outcomes passed at unwind bound two. Returning the original in-memory reference on a failed read failed the literal-length assertion. The executable tests exercise real filesystem errors, nonempty and nested contents, and quoting selection.

Kani also checks the filename decoder for all 128 possible one-byte non-UTF-8 paths. It passed all 588 checks at bound five and reached both coverage probes. The Mach-O duplicate-removal harness then supplies every three-entry history of the native paths 80 and BF (hex). Its decoder model accepts only those two encodings and returns their exact bytes. Both bytes would produce the same replacement character under lossy UTF-8. Kani checked exact byte identity, first-occurrence order, entry count and total space reserved by the production backend. Duplicate warnings were disabled. All 31,560 checks and both coverage probes passed at bound eight. Inserting each new path at the front failed the first-occurrence assertion.

A separate Mach-O writer harness covers every path length from zero through 16 and every byte string at those lengths, including all eight alignment cases. It compares the production reservation and writer against the expected command type, length, path offset, content, terminator and padding. It also checks sentinel bytes on each side of the command and the final write cursor. It selects an arbitrary output-byte index at unwind bound ten. All 31,601 checks and both coverage probes passed. Changing the writer's path-offset field from 12 to 16 failed the output-byte assertion.

```sh
cargo kani --tests -p bald-input-file-name --harness every_encoded_non_utf8_single_byte_path_decodes_to_its_original_byte
RUSTFLAGS=--force-warn=semicolon-in-expressions-from-non-local-macros cargo kani --tests -Z stubbing -p bald-macho-core --harness rpath_reservation_and_writer_agree_at_every_byte_and_alignment
```

In an uncommitted integration with main at `49cfdadb87`, 21 inventory, table-equivalence, operand-role and effect tests passed for the native and Wasm drivers.

## Native path operands and option boundaries

On Unix a separate `-o` can claim a filename such as `--output=x<FE>`, where FE denotes the byte 0xFE. The same word at the beginning of an option group sets the output to `x<FE>`. A Mach-O `-force_load` can claim the entire word as an archive name, and an actual positional separator can give it to the input loader. The original implementation rejected some of these invocations before the driver obtained its operands. It also registered only the suffix of a joined-looking output name.

The joined-output harness passes the real native argument registry one word. Kani chooses both the spelling (`--output=` or mixed-case `-OuT:`) and the parser's claim (whole word or suffix). The one-byte filename is FF. The harness checks the exact bytes and completion of the native argument accounting. It uses the production registry and decoder without stubs, with an unwind bound of 35. Both whole-word cases failed on the previous commit. All four choices reached their cover point on the fix, with zero of 1,370 checks failing. A mutation that lowercased the reconstructed prefix still consumed the word and failed specifically on the bytes of the mixed-case filename.

The executable matrix runs 160 invocations across ELF, COFF, Mach-O and Wasm with direct process arguments and response-file contents. It checks output names, image formats and bare-switch diagnostics. The Mach-O cases also inspect the actual runtime search path or require the symbol from the force-loaded archive. All 160 passed on the fix. The previous binary failed 72. Three more captures and their replays verify the Mach-O output filename, the archive member and the Wasm positional input. The complete automatic-selection and native-response surveys passed again. An integration with main at `72f0bc6a8e` passed 22 inventory, spelling, table-equivalence, operand-role and effect tests.

```sh
cargo kani --tests -Z stubbing -p bald-native-argv --harness joined_output_filename_identity_depends_on_which_word_the_parser_claims
python3 scripts/verify-cli-auto-handoff.py --linker target/debug/bald --native-operands-only
```

The paired argument-loading and whole-link instruction counts are recorded with the production change. [PR #37](https://github.com/kevinheavey/bald/pull/37)

### Short joined output

ELF and Wasm LLD accept `-ox<FF>` and create the image at the two-byte name `x<FF>`. Mach-O LLD rejects the option. COFF warns about it and keeps the previous output. ASCII text before the first undecodable byte matters. The automatic ELF driver interprets `-o=x` using GNU abbreviation rules and emits an ambiguity diagnostic. Named ELF LLD accepts the identical argument as the output `=x`. GNU ld.bfd also rejects this spelling. The implementation keeps this visible text available to the selected grammar and registers the native suffix by its original location in the argument buffer.

The matrix includes both named and automatic ELF, Wasm and Mach-O drivers, named COFF, and the pinned LLD drivers. It checks plain and equals-leading names, an equals sign inside the name, and a filename containing the literal internal marker before the invalid byte. Each case runs on the process command line and in a response file. ELF and Wasm reproduction archives must replay a short joined output to its basename inside the extracted archive. The expanded matrix passed 302 invocations. The preceding production commit failed 34 cases, including two captures that failed before replay.

The short-output Kani harness gives the production registry the visible spelling `-ox=` and the encoded byte FF. It checks registration before dispatch, then chooses whether the output handler receives the whole word or the part following `-o`. Both byte strings retain the literal equals sign. The preceding decoder failed both registration checks. The harness has no stubs and uses an unwind bound of 35.

```sh
cargo kani --tests -Z stubbing -p bald-native-argv --harness short_joined_output_retains_the_suffix_selected_by_the_driver
python3 scripts/verify-cli-auto-handoff.py --linker target/debug/bald --native-operands-only
```

A second harness starts with an encoded dash followed by any byte from 80 through FF. Kani chooses how the parser claims the word. An output operand must give the filesystem the two original bytes. An unknown option must give the diagnostic writer the five-byte internal spelling (a NUL followed by four exact hex digits). The registry must report an outstanding native word before the claim and none afterward. The path-to-name adapter checks the exact two-byte shape and calls the real filename encoder on those bytes. The UTF-8 model accepts only this fixture and returns the standard library's error for an invalid second byte. The production hex decoder and the diagnostic encoder both execute. The unwind bound is 35.

```sh
cargo kani --tests -Z stubbing -p bald-native-argv --harness native_dash_word_has_identical_bytes_as_a_diagnostic_or_a_claimed_path
```

On production commit `8b79842613` all eight harnesses in `bald-native-argv` passed. The long joined output property reached all four combinations (2,399 checks), the short joined output property reached both roles (2,357 checks), and the dash-word property reached all four endpoint/role combinations (2,672 checks). A mutation that trimmed the equals sign at the suffix boundary passed token accounting but failed the short-output byte assertion in both roles.

Paired Callgrind runs compared this change with its parent, `ec007aefd3`, using the median of three alternating pairs on one CPU. In optimized builds, 50 argument loads with 64 native short output options used 2.410% fewer instructions. The corresponding ASCII workload used 0.008% more. The largest increase among the other argument-loading workloads was 0.491% for 64 ordinary native input names. Five optimized whole-image Mach-O links ranged from 0.062% to 0.400% more instructions. These are instruction counts. Bare-metal elapsed time was not measured.

For whole ELF and Wasm links the comparison used debug binaries. Separate output, short joined output, and 64 short joined outputs changed ELF instruction counts by −0.010%, −0.009% and +0.075% respectively. The same three Wasm workloads changed by −0.012%, −0.012% and −0.016%.

A further 216 links check precedence. After a fallback destination, two output options name files differing only in the final byte (FE or FF). The input object lies between the two requests. Either request can come from its own response file. The survey exercises all ordered pairs of three ELF spellings, two Wasm spellings, two COFF spellings and Mach-O's separate `-o`. For each format the named driver, the automatic driver and the pinned LLD all wrote a recognizable image only at the last destination. This is executable evidence for those histories.

### PE image and import-library names without an explicit output

With no `/OUT` or module-definition file, lld-link derives the image name from the first object's stem in the working directory. The stem can contain native bytes. The extension is `.dll` for a DLL, `.sys` for a driver and `.exe` for an executable. In the DLL fixture the input exports a symbol, so an import library takes its name from the image unless `/NOIMPLIB` is present. An explicit `/OUT` supplies the complete image name.

The survey places `n<FD>.obj` alone, before `text.obj`, or after it, in an input directory separate from the output directory. It checks EXE, driver, DLL and DLL with suppressed import library, with and without explicit `/OUT`, via process arguments and a response file. Each case checks the exact set of files left in an empty output directory, the x86-64 PE signature and the import archive signature where expected. All 144 invocations passed with the production correction. On its parent Bald failed 32 cases: a native input alone could leave the default `a.out`, and a native first input followed by a text input could select the second stem. All 48 pinned lld-link cases passed on the same host and fixtures.

The Kani harness starts with two parsed direct object inputs, one text and one containing byte FF. It varies their order, DLL mode, driver mode, explicit image name, and suppression of the import library. The resolver chooses the first eligible input, the image extension, and whether to derive a library name. At the standard library boundary, two path-operation models are restricted to the fixture's directory and extensions. An ordinary test compares them with `Path::file_stem` and `Path::with_extension` on every path they receive. An attempted module-definition file read fails the proof. Kani reported zero failed checks out of 37,823 and reached all four coverage probes at unwind bound 14. User-supplied import-library paths and module-definition files are outside this proof.

The original discrepancy was found with the reference linker. Kani independently rejected the previous resolver when the native object came first in a DLL link with an implicit output and enabled import library. The exact image-name assertion failed. Checking all five symbolic choices on that previous implementation exceeded the cloud host's memory, so the negative run fixes the five choices to that single case. The positive run on the correction keeps all five symbolic.

```sh
cargo kani --tests -Z stubbing -p bald-args-pe-defaults --harness first_object_and_explicit_out_determine_pe_image_and_import_library_names
cargo test --locked -p bald-args-pe-defaults
python3 scripts/verify-cli-auto-handoff.py --linker target/debug/bald --native-operands-only
```

Compared with `8b79842613`, paired optimized runs of 100 calls to the production PE name resolver used 4.871% fewer instructions with a text input, 1.209% fewer with explicit output, and 4.112% fewer for a DLL. The native-first workload used 3.218% fewer instructions while selecting a different output stem. The largest decrease was 33.910% when the resolver passed 16 excluded definition inputs before reaching the object. Four whole PE links with debug binaries used 0.006% to 0.033% more instructions. For the native link the output changed from `a.out` to the reference filename. Each figure uses the median of three alternating Callgrind pairs on one CPU. An integration with main at `c44b7062ca` passed the 22 inventory/grammar tests and both PE defaults tests.

### PE dotfiles, definition names and the name a consumer imports

When lld-link replaces a filename extension, the final dot in the last path component counts even when it begins the component. A first object named `.obj` supplies the default image name `.exe` or `.dll`. An explicit image named `p.q/.api` gives an implicit import library named `p.q/.lib` and corresponding `.pdb` and `.map` side files. In a definition-only link with `/OUT:p.q/.api` and no module name, the import library must tell the consumer to load `.dll`. The previous Bald binary wrote `.api.lib` and recorded `.api.dll`. These discrepancies were discovered by comparing executable outputs with pinned lld-link.

Two properties check the production naming rules without stubs. On Unix, Kani checks the complete result length and every byte position of extension replacement for every input of zero through four bytes and either `lib` or `pdb`. A forward scan specifies which dots are in the final component. The production code scans backward. All four coverage probes passed, including a native-byte dotfile and a dot in a directory name (693 checks, unwind 10). The module-definition proof uses every four-byte name, an optional absent name, both `NAME` and `LIBRARY`, GNU and COFF modes, and both image kinds. For an implicit destination the declaration supplies the extension. For the name stored in an import library, GNU uses the declaration and accepts both slash styles, while COFF uses the link mode and host separators. Kani checked every output position and reached all three coverage probes (1,019 checks, unwind 10). The proofs start after the definition name has been parsed.

For the concrete explicit image `.a`, Kani failed the expected `.lib` assertion on production parent `bb302483d8` and passed on `4210753bbd`. The negative comparison models Rust’s previous `Path::with_extension` call on precisely `.a` with extension `lib`. An ordinary test checks that model against Rust. The corrected path executes the new production helper.

The existing PE resolver harness now checks the two fixture filenames against Rust's `Path::file_name` and all nine fixture replacements against the production COFF helper in an ordinary test. All 32 state combinations passed again (38,023 checks at unwind 14, all four coverage probes reached). Requests to format a missing filename or read a definition fail this two-object fixture. In separate scratch builds, ignoring a leading dot failed the extension proof's length assertion, and swapping the COFF DLL and EXE suffixes failed the module-name proof's byte assertion.

The executable survey runs 440 producer cases with the named Bald driver, the automatic driver where an object supplies machine evidence, and pinned lld-link. It covers explicit output overriding definition names, implicit output, dotfiles, directory names with dots, raw filename bytes, PDB and map names, repeated and empty `/IMPLIB`, and `/NOIMPLIB` before and after an explicit library. It checks file locations, PE machine and DLL flags, the PDB signature, and that each requested map has content. In 260 cases it links a separate executable with pinned lld-link against the produced import archive and reads the exact DLL name and symbol from the consumer's PE import table. The definition-only cases run the named drivers. The 12 colliding-path cases check Bald's existing rejection before it writes files and pinned lld-link's choice to leave the image at the colliding path. Bald's previous production commit failed 168 of the 440 producer cases. On `4210753bbd` all producer and consumer checks passed.

```sh
cargo kani --tests -p bald-args-pe --harness coff_side_output_replaces_only_the_last_dot_in_the_last_component
cargo kani --tests -p bald-pe-definition-types --harness definition_destination_and_embedded_module_name_follow_their_own_grammars
cargo kani --tests -Z stubbing -p bald-args-pe-defaults --harness leading_dot_output_yields_the_lld_link_import_library
cargo test --locked -p bald-args-pe-defaults
python3 scripts/verify-pe-output-names.py --linker target/debug/bald
```

On `4210753bbd`, instruction counts measured only while the optimized production name resolver was executing fell by 12.961% for an ordinary input, 42.373% for explicit output, 42.923% for a DLL, 24.887% for a native first input, and 1.895% for an object preceded by 16 excluded definition inputs. Each workload calls the resolver 100 times. The whole-link runs used debug builds and counted startup through exit. The four PE workloads (ordinary, explicit, DLL, and native) each increased by 0.003%, rounded to three decimal places. Both measurements use the median of three alternating Callgrind pairs on one CPU. Elapsed time on bare metal is unmeasured. A temporary merge with main at `ec179c9505` passed all 22 spelling and option-role tests and the three PE defaults regressions.

### ELF stack options, image headers and per-input diagnostics

On x86-64, ELF links can produce a read/write stack, an executable stack, or no stack program header. The outcome depends on the driver, the order of `-z` keywords and the stack notes in the objects. The executable survey uses all 47 histories in its table (zero, one or two keywords and four three-keyword reversals) with 12 ordered input selections. Each object explicitly requests an executable stack, declares a non-executable stack, or lacks the note. The check reads the presence, flags and memory size of `PT_GNU_STACK` and checks the diagnostic text against the responsible inputs. GNU links name the first executable-note input in binutils and list all such inputs together in Bald's GNU mode. GNU's missing-note default depends on the binutils build. The survey probes it on the reference linker. Bald follows the upstream x86-64 default, and the Debian binutils 2.44 reference here disables it.

Kani checks one transition in the production keyword-value handler from every prior combination of explicit permission, omission, conditional permission and optional 64-bit size. It then calls the ELF argument builder and checks all four fields handed to the backend. Explicit permission clears omission. A conditional request persists across explicit permission changes, defers a forced non-executable stack to the input notes, and preserves a forced executable stack. A size assignment preserves those choices. The proof uses both parsing modes, five literal keywords (`execstack`, `noexecstack`, `nognustack`, `execstack-if-needed`, and `stack-size=4096`) and executable output. The previous state is unrestricted, so the transition assertions compose across sequences of admitted keywords. The proof starts after recognition of the keyword. At unwind 24 Kani reported zero failures across 36,368 checks (2,061 unreachable) and reached all three coverage probes, without stubs. In a scratch build, deleting the builder's conditional override failed the handoff assertion for GNU `noexecstack` followed by `execstack-if-needed`.

A separate test calls the production driver dispatcher 960 times. It checks the GNU and LLVM defaults, verifies that joined and separate forms leave the following positional input intact, and compares the state for admitted keywords with the verified value-handler transition. For an ignored keyword it checks the retained LLD warning or the GNU deferred diagnostic and the preservation of the preceding diagnostic and stack settings. It exhausts the two modes, five keywords, both spellings, all permission and omission combinations, and four previous size values (absent, zero, 4096 and the maximum 64-bit size).

When two different inputs requested an executable stack without permission, pinned ld.lld reported both. Bald stopped at the first, including when `--noinhibit-exec` allowed the link to continue. Production commit `becaf9d795` reports each requesting input. The error limit applies to hard errors and to recovered warnings promoted by `--fatal-warnings`. Ordinary recovered warnings retain both filenames even at `--error-limit=1`. Ignoring warnings and requesting an executable stack are also checked. Single-threaded reference diagnostics make the two input orders reproducible.

The survey passed 5,724 links on that revision, covering both `-z KEYWORD` and `-zKEYWORD` for each nonempty history. Each GNU driver ran 1,116 cases. Pinned ld.lld, Bald as ld.lld and Bald's automatic driver each ran 1,164, including 48 combinations of error limit, warning suppression, fatal warnings, recovery and input order. The previous production commit failed 72 of the 96 diagnostic cases run against the named and automatic Bald drivers. Reference linking exposed this bug. These cases cover x86-64 executables. The partial-link checks below also cover x86-64 relocatable output. Other architectures and additional `-z` keywords remain open.

```sh
RUSTFLAGS=--force-warn=semicolon-in-expressions-from-non-local-macros cargo kani --tests -p bald-args-parse-b --harness stack_switches_preserve_precedence_through_the_elf_handoff
cargo test --locked -p bald-args-parse-b --test stack_dispatch
cargo test --locked -p bald --test elf_options lld_noinhibit_downgrades_executable_stack_with_counted_warning
python3 scripts/verify-elf-stack-options.py --linker target/debug/bald
```


Compared with parent `4210753bbd`, three alternating, CPU-pinned Callgrind pairs measured 0.049% more instructions for one non-executable input, 0.042% more for 32 such inputs, and 0.045% more for two executable-note inputs permitted by `-z execstack`. With two recovered warnings the increase was 0.094%, including the additional diagnostic. These are whole-link instruction counts in debug binaries with fork and incremental linking disabled. Stripping the benchmark copies preserved the executable code bytes. Bare-metal elapsed time and optimized binary performance are unmeasured for this change.


### Stack permissions across a partial link

The five drivers also produced 480 x86-64 relocatable objects from eight option histories and 12 ordered input selections. The survey reads each object's type, program headers, and the type, flags and size of its `.note.GNU-stack` section when present. GNU ld and pinned ld.lld then link each object into an executable without the original switches. The survey checks the final `PT_GNU_STACK` permissions and size, or the originating filename when LLVM rejects an executable-stack request. All 1,440 partial and consumer links passed.

The partial output can convey a missing note, a non-executable note or an executable note. A stack size from the partial-link command does not propagate. For example, on x86-64 GNU ld with `-r -z execstack` emits an executable note when a missing-note input comes before an ordinary note. Reversing the inputs gives an ordinary note. Pinned ld.lld emits an ordinary note in both orders. The reference consumers read the object made by each producer, including Bald in automatic mode.

### GNU input aggregation and warning attribution

The Kani harness calls the production GNU stack aggregator for every prefix of zero to three objects. Each object independently has a missing, plain or executable stack note, may contain metadata only, and is either regular, just-symbols, COMMON storage or a linker-created COMDAT holder. The target machine ranges over every 16-bit value, the requested size over every 64-bit value, and the notes-only policy over both settings. It checks header presence, executable permission and which input to name against an independent scan of the admitted set. A positive size can create a header without input notes. An executable note on an excluded input cannot grant permission. When missing notes imply permission, GNU policy names the last qualifying input.

Each object has one real section. The fixture calls production section classification and supplies a fixed thread-local hash seed for an unused archive lookup table. The runner sets checked bounds of two for scanning that section, four for scanning three inputs and 17 for other loops. Kani reported zero failures in 1,382 checks (17 unreachable) and reached all five coverage probes. Removing the production COMMON exclusion failed all three output assertions. Changing the scan to retain the first missing input previously failed the filename assertion.

The native suite exercises 442,368 combinations and independently checks all 65,536 machine values. An earlier symbolic counterexample involving two COMMON inputs was specific to the proof fixture. With the same production code, oracle, symbolic inputs and bounds, placing the three objects in separate local variables passed. Restoring `array::map` followed by `each_ref` in that fixture reproduced failures in all three output assertions. The exact native regression also passed as a Kani proof with separate locals.

```sh
python3 scripts/kani.py bald-elf-stack-policy
cargo test --locked -p bald-elf-stack-policy
```

## Mach-O forced and repeated inputs

In the arm64 dylib fixtures, the first occurrence of a resolved archive spelling determines which members are loaded. For example, `apple.a -force_load apple.a` leaves an unreferenced member out. Reversing these arguments loads it. If a skipped occurrence contains an unused metadata file, inspecting it can turn a successful link into a failure under `-fatal_warnings`. The named and automatic drivers both exhibited this failure. The final global `-all_load` or `-noall_load` also affects earlier inputs. Global or individual forcing makes a loose input in `--start-lib` eager.

The executable survey checks 333 command lines each with named Bald, automatic Bald and the pinned ld64.lld. It varies three archive occurrences, the position of the global switches, whether a member is needed, archive versus loose input, and exact or aliased path spellings. Successful links must have the expected Mach-O header, exact defined symbol set and warnings. Failed links must report the expected diagnostic and leave no image. The Unix run included an undecodable archive name, an option-looking literal name and a literal name resembling the native argument marker. The survey found 96 mismatches on the original binary. All 999 links passed with the correction. Three additional links per linker checked whether a loose LLVM bitcode definition survived a normal, globally forced or individually forced lazy scope. [Cumulative production fixes, including the commits from #35](https://github.com/kevinheavey/bald/pull/37)

The Kani harness exercises the production `-force_load` handler, argument iterator and native-path decoder on Unix. The operand is either the literal spelling `-all_load` or a transported path whose bytes are 61 FF. For both named and cross-driver parsing it checks exact operand consumption and identity, local whole-archive activation, and preservation of independently chosen preceding, following and global load modes. The bound is one input on each side and an unwind limit of 36. File-list reads, diagnostic formatting, and constructing or dropping an anyhow error fail the proof if reached. Each operand has its own compiled instance of the same checks. This keeps its byte length concrete during symbolic execution. On the original parser the native case failed because the transported filename remained unconsumed. With the fix Kani reported zero failures in 8,223 checks and reached both coverage probes. In a scratch copy, inheriting the ambient whole-archive mode for the forced input made the activation assertion fail for both operand types. The proof starts after native transport. In separate real links, pinned ld64.lld accepted both a name beginning with a dash and a name beginning with an at-sign when each also contained byte FF. Bald rejected both during transport, including with the production correction. General filesystem aliasing, response-file expansion and backend archive contents are also outside this harness.

```sh
python3 scripts/verify-macho-archive-loading.py --linker target/release/bald
```

## Wasm target features, shared memory and active inputs

Two active objects can use a feature that another input forbids. Bald previously reported a single conflict without filenames and omitted higher-priority shared-memory errors. Comparing complete diagnostics against pinned wasm-ld exposed the bug. The old binary disagreed in all 64 focused histories. Production commit `511827008b` matched the reference in all 64.

The feature survey runs 656 histories on pinned wasm-ld, named Bald and automatic Bald. Another 126 histories cover entry and export diagnostics, 20 cover runtime exports, and 55 cover unresolved-symbol policies and successful links with warnings, for 2,571 links in total. Its seven feature-list histories cover absent, empty and repeated lists, extra features, duplicates and both dash spellings. Active inputs include two users, two denying inputs in different orders, and a regular archive selected lazily or by whole-archive. The survey combines the default or repeated checking flags with ordinary, relocatable, PIE or shared-memory output. It checks the actual Wasm target feature names and prefixes, the relocatable linking section, and preservation of an existing output on failure. Error limits zero through seven exercise precedence across shared-memory denial, missing prerequisites, allow-list rejection and per-input conflicts. The comparison removes driver-specific prefixes and translates the reference's bare archive member to Bald's public `archive(member)` spelling.

The pair fixture declares bulk-memory before atomics. Both can be rejected, and the survey checks the complete report at each error budget. The pinned reference agrees on the order for this pair. Other combinations remain open because Bald sorts independent allow-list rejections by name and wasm-ld visits its internal map. The comparison covers attached feature lists, regular Wasm32 objects, and up to four loose objects or one archive member.

The differential survey found a separate precedence bug. A missing explicit entry terminates the link before checking exports or features. Missing required exports accumulate in argument order, including repeated names. Hard export errors and feature errors share one budget. Ordinary unresolved-symbol warnings precede the hard errors without spending that budget. Promoting them with `--fatal-warnings` spends it. The 126 histories include optional exports, ignored undefined symbols, five output kinds and error limits zero through three. They also check the single-dash spelling `-error-limit=0`, which the reference parses as a joined `-e` entry named `rror-limit=0`. The double-dash spelling sets the limit. The old binary failed 86 histories per Bald driver. Both drivers matched all 126 with production commit `6119705fcd`.

A Kani harness follows valid unresolved-symbol requests through the production resolver into the backend's missing-export handler. It varies the report, ignore, import-dynamic and default modes, independent warn, allow and import requests, fatal and quiet diagnostics, and every machine-sized error limit. With two earlier errors in the buffer, it checks whether the handler appends a third, delegates to the warning sink, or does neither. The harness fixes unrelated hash seeds, replaces diagnostic formatting with an empty string, and records calls to the warning sink. All 571 checks passed and Kani reached all four coverage probes. Changing the buffer cutoff from inclusive to exclusive failed the append assertion at the exact limit. The real links check message bytes and whether quiet warnings are visible. A separate induction proof in `bald-wasm-unresolved` covers argument histories and invalid policy operands.

For each of five output modes the survey requests both a defined and a missing export. It exercises eleven policies, including repeated warning promotion and unresolved-symbol overrides. On successful final links it checks the defined function's export and the absence of the missing symbol. The relocatable outputs have neither name in the export section. On failure it checks the exact diagnostics and the original output bytes. Two histories per mode use Bald's `--no-warnings` extension, for which the pinned reference must report an unknown option.

The native exhaustive test compares the production collector with an independent oracle. It enumerates all ordered triples from six declaration patterns, eight active-input masks, five base lists and four extra lists. It varies shared memory, feature checking, zero to two earlier export errors, and every distinct output cutoff including unlimited and the maximum machine-sized limit. The oracle checks the output feature set or the entire report, including the first responsible input and the public archive-member spelling. All 1,855,194 collector calls passed. Changing attribution to the last declaring input failed the filename check. Reversing the export and feature phases failed the complete-report check.

Kani separately verifies the production error limiter for every machine-sized input length and limit. It checks the exact number of remaining lines from the iterator's size hint and the identity of each of the first twelve lines, including the bytes of the truncation notice. Counting producer calls checks that formatting stops after the first suppressed diagnostic. All 264 checks passed and all four coverage probes were reachable. Removing the extra read at the budget boundary failed the size assertion. The complete report assembled from arbitrary active inputs still has no symbolic proof. The native matrix and real links exercise that composition.

A Kani proof feeds every combination of relocatable, shared, PIE, shared-memory and cooperative-threading requests through the production interface and link validators, with other requests at their defaults. For accepted requests it checks the six runtime symbol slots used by the relocatable writer, including the exact name bytes and availability of the stack pointer and TLS definitions. Cooperative threading selects the initial stack pointer and TLS base names. It also checks the image writer's TLS initialization predicate with both a permanently present initial TLS base and a separately mutable or immutable ordinary TLS base. The bound is two globals and unwind eight. Unused hash tables receive a fixed hash seed. The new harness passed 652 checks and reached all three coverage probes. A mutation that always returned the ordinary TLS base failed the symbol-name assertion.

Twenty additional histories use all five valid output kinds and four threading requests. Each requests all eight candidate names with `--export-if-defined`. The three linkers check the exact names and kinds exported by the empty final module, the absence of runtime exports in these partial objects, and the rejection of conflicting modes. An ordinary final link can export `__tls_base` even in single-threaded mode. Availability in the relocatable writer and exports in a final module have distinct checks.

On six successful workloads the optimized collector used 0.59% to 9.52% fewer guest instructions than parent `96dfe6f669`. The largest decrease was for 2,048 objects with features only on the last one. The comparison used three alternating Callgrind pairs pinned to one CPU, with 15 iterations per process, and checked identical output fingerprints. Counts include fixture construction and startup. This measures successful feature collection. For the entry/export fix, three alternating CPU-pinned Callgrind pairs compared whole debug links against parent `511827008b`. The median instruction changes were +0.0007% for one final object, +0.0089% for a defined entry and export, and +0.0047% for 32 objects with shared memory. Relocatable links used 0.0964% fewer instructions for one object and 0.2033% fewer for 32 objects. All five produced byte-identical output before and after. These measurements cover guest instructions. Bare-metal elapsed time remains unmeasured.

```sh
cargo test --locked -p bald-wasm-features
cargo test --locked -p bald --test wasm_links shared_memory_empty_tls_and_feature_errors
cargo test --locked -p bald --test wasm_links missing_entry_and_exports_have_distinct_priority_over_feature_errors
python3 scripts/kani.py bald-wasm-output-kind bald-wasm-options bald-wasm-unresolved bald-wasm-select
python3 scripts/verify-wasm-feature-options.py --linker target/debug/bald
cargo bench --locked -p bald-wasm-features --bench collect -- 2048 4 sparse-last 15
```

## Native fixed-operand aliases and image effects

A reference link found that `-O2 --icf=none` folded two private functions in Bald while `-O2 -no_deduplicate` kept separate addresses. Pinned ld64.lld kept both symbols distinct with either spelling. A second reference check found that an earlier `--icf=safe_thunks` could still reject a valid x86-64 link after the user selected a different ICF mode. Bald now retains one ICF request through parsing and checks the architecture and issues its implementation warning only for the final thunk request. The existing optimization default when neither disable spelling is present is outside this comparison.

The Mach-O Kani proof calls the production option handler with either disable spelling, all four prior ICF requests, any prior deduplication setting, any eight-bit optimization level, and either syntax mode. The handler must consume only the switch, disable both explicit and optimization-driven folding, clear a prior thunk request, and preserve the optimization level. It starts after argument recognition and ends before the writer. It traps unexpected diagnostic formatting and disables backtrace capture. With unwind 24, Kani reported zero failures in 37,698 checks (2,311 unreachable) and reached both coverage probes.

The Mach-O survey checks 108 links. It varies arm64 versus x86-64, the presence of `-O2`, and earlier all-fold or safe-thunk requests. The final switch is one of the two disable spellings or `--icf=all`. For every case, the reference, named Bald and explicitly selected Bald must produce the expected equality or inequality of the two private symbol addresses and leave no superseded thunk diagnostic.

The COFF survey checks 360 links for x86-64 executables and DLLs. It varies all four COFF prefixes, mixed case, repeated and comma-separated swap requests, and simultaneous driver, binding, isolation, integrity, app-container and terminal-server settings. It reads the file and optional-header bits and checks three malformed values for the exact diagnostic suffix and absence of an output image. The reference check exposed two diagnostic differences. An empty operand now reports a missing argument, and an invalid comma-separated item retains its original case.

Kani checks the production PE functions that supply these two fields to the writer for all combinations of their boolean inputs, all three terminal-server settings and both image kinds. It checks seven optional-header bits, three file-header bits and the absence of any other bits in either contribution. It starts from resolved PE options, with the remaining fields held at their defaults. With unwind 12, all 422 checks passed (four unreachable) and both coverage probes were reached. Wiring the removable-media bit to the network setting failed the corresponding assertion.

```sh
cargo kani --tests -p bald-pe-driver-lld-options --harness resolved_pe_options_select_only_their_documented_header_bits
cargo kani --tests -Z stubbing -p bald-args-parse-macho --harness explicit_icf_disable_overrides_every_prior_request
cargo build --locked -p bald --bin bald
python3 scripts/verify-native-fixed-aliases.py --bald target/debug/bald
```

Across seven parser workloads, the optimized fix used fewer Callgrind guest instructions than its production parent `6a024a972f`. Each process parsed the command 100 times. The median of three alternating, CPU-pinned pairs changed by −0.038% for an ordinary Mach-O parse, −0.035% with the disable alias, and −26.439% with 64 alternating all-fold and disable switches. COFF changed by −0.014% for an ordinary parse, −1.199% for one mixed-case swap list, and −9.656% for 64 lists. An ordinary ELF parse changed by −0.033%. These counts include process startup, parser finalization and drop. Whole-link elapsed time on bare metal remains unmeasured.

## ELF loader flags and paired `-z` requests

The pinned LLVM ELF driver's `getZFlag` calls declare 14 pairs of positive and negative keywords. The source check compares the literal pairs with the checked-in inventory and fails on a new call shape. It also rejected a scratch upstream rename of `nolrodata-after-bss`. An ordinary Rust test runs the public parser on every three-switch history for 13 recognized pairs, alternating joined and separate forms. Each command ends with a contrary-looking switch used as the output filename. The test checks both the selected policy and the literal output name. For the remaining `keep-data-section-prefix` pair, which LLD 23 accepts without changing its output, a further 16 histories check that Bald takes the spellings without a warning. This inventory covers paired switches declared with that LLVM helper. Other `-z` keywords have separate recognition paths. A second public-parser test crosses every ordered pair of the 26 recognized spellings, for 676 histories. It checks all 13 resolved requests after each history, including unset fields and the PAC target restriction.

The common-handler transition proof covers eleven pairs. It checks all three possible prior states of each optional weak-symbol, relocations and text-relocation request, both states of each boolean, and the separate RELRO-explicit marker. Each spelling must be recognized and replace only its own request among these fields. The defaults harness passed 200 checks (two unreachable), and the transition harness passed 32,846 checks (2,038 unreachable) with both coverage probes reached. The defaults proof uses unwind 16 and the transition proof uses 32. Changing the RELA spelling in a scratch copy of the proof table failed the upstream inventory check.

The [three-policy link checks](elf-command-line-interactions.md#lld-paired--z-options) follow the weak-symbol, relocation-format and start/stop collection requests into x86-64 PIE images. This includes Bald’s explicit unsupported-feature diagnostic for a final REL request on x86-64. Parser acceptance of both spellings alone does not establish backend support for both encodings.

A reference comparison exposed two missing negative spellings. LLD accepts `-z nolrodata-after-bss` and `-z nopac-plt`. Bald warned and retained any earlier positive request. The production change in #37 restores normal x86-64 section order, clears the AArch64 PAC PLT request and removes its target restriction. It preserves unrelated active target options. These differences were found by comparing driver behavior.

Two driver harnesses compile the production `-z` handler directly. They start in named LLD mode, check the default layout and PAC policies, then choose either previous layout setting, either consistent PAC setting, and the positive or negative spelling. The target list can contain either or both of two unrelated restrictions. An active PAC restriction can occur before them, between them or after them. A layout switch must preserve the entire list. A PAC switch must preserve the other restrictions in order, append PAC exactly once on enable, and remove it on cancellation. The fixture reserves three target slots. An unexpected warning or diagnostic formatting fails the proof, host backtraces are disabled, and parser destruction is outside its scope. A Kani run starting at the full parser dispatcher exceeded the host’s memory. The public-parser matrix covers recognition and operand ownership separately. The PAC proof passed 3,186 checks at unwind 12 (95 unreachable). The layout proof passed 3,184 at unwind 20 (109 unreachable). Each reached the two coverage probes for its selected pair. The two probes for the other pair are unreachable by construction.

On the pre-fix driver at `3e2c0c8461`, two concrete Kani runs began with both settings enabled and the target list `ForceBti, PacPlt, PauthReport`. The old warning was allowed to return so the assertions could inspect the resulting state. A final `nopac-plt` failed the PAC-flag assertion, and a final `nolrodata-after-bss` failed the layout-flag assertion. The fixed production handler passes the symbolic checks above. These counterexamples reproduce the two earlier reference-link findings.

The loader-keyword Kani harness starts with arbitrary 64-bit values in each of the three flag words and either previous binding mode. For each of 14 keywords it checks the production LLD-ignore predicate against the GNU-only spelling set. For an accepted word it calls the real handler and checks the exact new bits and absence of a warning. This one-step property composes across arbitrary histories of accepted keywords. It checks that the resulting words and binding mode survive construction of the ELF arguments for executable, shared, PIE and relocatable outputs. The full parser assigns the driver's `ld_lld` field after the ELF argument builder returns. An early version of the harness incorrectly expected that assignment inside the builder. The public-parser test checks the final field. The executable survey exercises actual warning dispatch. Kani passed 36,654 checks (2,084 unreachable) at unwind 32 and reached both coverage probes.

The backend harness calls `configure_dynamic_flags` for all 23 ELF architectures, including AMDGPU and x32, both driver policies, symbolic and immediate binding, shared/PIE bits, and arbitrary request bits outside those synthesized by the layout. The global offset table has zero to two entries chosen from ordinary addresses, descriptors and each of the three static-TLS offset forms. The harness checks the immediate-binding bits in both `DT_FLAGS` and `DT_FLAGS_1`, PIE, GNU's DSO-only flags, preservation of unrelated bits and the target-specific static-TLS flag. It uses the ordinary table scan. The dense-address shortcut is outside this proof. The original 21-architecture run at unwind eight passed 1,426 checks (83 unreachable) and reached both coverage probes. Retaining library-only flags in a GNU PIE failed the corresponding Kani assertion.

The survey passed 2,621 link invocations, including 1,041 GNU loader-flag cases, 1,388 LLD loader-flag cases and 192 LLD target-option cases. It checks x86-64 ELF dynamic segments from GNU ld 2.44, pinned ld.lld, and named and explicitly selected Bald. The LLD cases also use automatic selection. It covers all singles and ordered pairs of 14 keywords on shared libraries, then crosses EXE/PIE/DSO, initial-exec TLS references, legacy dynamic tags and symbolic binding for five histories. It compares the complete selected tag/value pairs and ordered unknown-keyword warnings. A partial-link check then sends the result to a fresh shared link. The TLS demand survives and the partial link's loader flags do not carry over. Across 192 additional x86-64 and AArch64 invocations, the checks read section addresses, the AArch64 PLT instruction and its PAC dynamic tag, and verify when an x86-64 target error must leave no image. The AArch64 fixture carries the PAC input property. Missing-property diagnostics are outside the matrix.

```sh
python3 scripts/check-elf-z-pairs.py "$llvm_source/lld/ELF/Driver.cpp"
cargo test --locked -p bald-args --test elf_z_pairs
cargo test --locked -p bald-args --test arguments -- last_wins
cargo kani --tests -Z stubbing -p bald-args-parse-b --harness a_loader_keyword_changes_only_its_requested_bits
cargo kani --tests -p bald-layout-dyn-init --harness dynamic_flags_preserve_requests_and_apply_driver_and_tls_policy
python3 scripts/verify-elf-loader-flags.py --bald target/debug/bald
```

The optimized public parser was compared with its production parent `3e2c0c8461` using the same executable name and one pinned CPU. Each process performed 100 parses. Over three alternating pairs, median Callgrind guest instructions were unchanged for ordinary input, +0.015% for one `-z now`, +0.169% for 64 mixed existing keywords and +0.014% for one positive PAC request. Cancelling the layout or PAC request reduced instructions by 7.041% and 6.765%, respectively. These counts include process startup and teardown. Bare-metal link time remains unmeasured.


## ELF text prefixes and identical-code folding

The positive and negative `keep-text-section-prefix` requests select whether the first dotted component of `.text` and `.ltext` remains in the output name. The six distinguished components are `hot`, `unknown`, `unlikely`, `startup`, `exit` and `split`. The public-parser check exercises both spellings and protects an option-looking output filename from being consumed as a request. The two backend Kani harnesses call the production default section-naming function and the parse-time placement hint. For every suffix of zero to twelve arbitrary bytes, both keep settings, the bare base name and either state of the x86 large-section flag, the full classifier must choose the specified output. If the hint returns a result, it must select the same output and preserve the allocated, non-TLS attributes. This checks both scriptless paths on executable x86-64 PROGBITS input. The only stub turns an unexpected lookup of a legacy constructor filename into a failure. At unwind 20, each harness passed 2,678 checks. All four coverage probes were reached.

The link survey passes 36 identical functions through each of 488 x86-64 links with pinned LLD and the named, explicit-flavor and automatic Bald drivers. Each spelling stem has an exact match, a dotted child and a near miss in both code families. The checks read symbol section indices and values and compare the complete partition of functions sharing an address. They vary both flag orders, `--icf=none/all`, and two `--keep-unique` exemptions. A replacing script groups hot and unlikely functions together in each code family. A partial link must retain the original section identities so its consumer can choose the policy anew. Dropping the final negative switch in a disposable forwarding wrapper failed the section-name assertion for `.text.hot`. The image checks exercise the folding algorithm and script placement on these fixtures. The symbolic proof ends at section naming and the placement hint.

```sh
cargo kani --tests -Z stubbing -p bald-section-hints --harness kept_text_sections_agree_with_parse_time_hints --harness kept_large_text_sections_agree_with_parse_time_hints
python3 scripts/verify-elf-text-prefixes.py --bald target/debug/bald
```

## PE version fields and MinGW subsystem precedence

The [CLI precedence review](cli-option-precedence.md) covers how invalid earlier values, forwarded arguments and conditional outputs interact. The current LLVM MinGW path selects borrowed components in `bald-args-pe-lld::versions` and sends up to two winning options to the shared COFF handler. The earlier parser proof below exercises the numeric setters in `bald-args-pe-values`. Its result does not establish the new selection step. The public parser tests and the expanded reference survey cover that step.

The MinGW driver accepts both standalone version components and versions attached to subsystem names. In LLVM's MinGW driver, any standalone OS or subsystem component switches the whole command to component-wise resolution. In that mode a bare subsystem name preserves both earlier components, and a major-only name preserves the earlier minor. Without such a switch, the last subsystem name supplies the whole version, with a missing minor defaulting to zero or a bare name selecting 6.0. Forwarded COFF options take effect after this translation even when they occur earlier in the original argument list.

The first reference mismatch came from `--major-os-version=12 --subsystem=windows:7.9 --subsystem=console:8`. Bald wrote subsystem version 8.0 and pinned LLVM wrote 8.9. Before the fix, 96 of 808 header comparisons differed. Running the parser proof against the previous implementation independently failed the assertion on the final subsystem version. The production regression tests also cover forwarding, including both argument orders.

The parser proof starts from the state produced by a full subsystem name with any two 16-bit version components. A second name is bare, has major 8, or has version 8.3. A standalone major OS, major subsystem or minor subsystem component of 12 can precede or follow the name, or be absent. Kani runs the production numeric parser, colon splitter, setters and MinGW finalization. It checks the winning name, both subsystem components and the OS version. The name lookup accepts only the literal console name and returns its known ID. Unexpected warnings, error formatting and default output derivation fail the proof. At unwind 32, all 3,055 checks passed (121 unreachable) and both coverage probes were reached. The link survey exercises the actual lookup, argument dispatch and forwarding. Malformed operands and histories with arbitrary numbers of switches are outside this parser proof.

A second proof assigns seven independent 16-bit values to the OS, image and subsystem version pairs and the subsystem ID. It runs the production header builder and writer for x86 PE32 and x86-64 PE32+, with both native and GNU layouts. It follows the DOS header pointer and checks image magic and the seven fields at their specified offsets. The fixture uses a 512-byte buffer, empty section lists and no custom DOS stub. The proof uses unwind 8. All 1,576 checks passed (36 unreachable), and the coverage probe was reached. A scratch writer that stored the subsystem minor in the image-minor slot failed exactly the assertion at offset 46. The existing protection and relocation header proof also passed all 1,630 checks with both coverage probes reached.

```sh
cargo test --locked -p bald-args --test arguments -- next_batch50_pe pe_numeric_policies mingw_forwarded
cargo kani --tests -Z stubbing -p bald-args-pe-options --harness mingw_version_components_survive_a_later_subsystem_name
cargo kani --tests -Z stubbing -p bald-driver-options --harness only_the_coff_grammars_normalize_question_prefixes
cargo kani --tests -Z stubbing -p bald-pe-write-headers
python3 scripts/verify-pe-version-options.py --bald target/debug/bald --gnu-ld ld.bfd
```

The 808 precedence comparisons passed against pinned lld-link, pinned LLVM MinGW and GNU ld 2.44. For each 32-bit and 64-bit object, the survey ran named drivers and a second route through Bald (explicit LLD selection for MinGW, automatic selection for COFF and GNU PE). It checked mixed-case COFF options, repeated options, omitted components, standalone OS and image versions, joined and separate GNU operands and forwarded COFF overrides. The seven comparisons per header concern the three version pairs and subsystem ID.

The survey ran a further 192 comparisons drawn from version spellings in the three inventories. All 1,000 comparisons passed on the corrected branches. The additional cases exposed a second divergence. Pinned lld-link and named Bald accepted `/?OSVERSION:12.3`, but automatic Bald opened it as a filename. The dash-question spelling produced an unknown-flag diagnostic instead. The automatic parser now checks question-prefixed tokens against the production COFF grammar before normalizing them. Unrecognized slash-question names and nested absolute paths remain literal inputs. The regression test checks the OS, subsystem and image fields together with those two kinds of filenames. The inventory survey expands all four COFF prefixes, every listed MinGW joined and separate spelling, and both valid GNU operand forms. A single dash before a GNU name starting with `major-` or `minor-` instead introduces the short emulation option `-m`. Those words are outside the valid version-operand cases. The prefix harness calls the production normalizer with each of the eight driver grammars and four concrete words formed from the two prefixes, a mixed-case version key and an unknown non-ASCII name. It checks whether the real table lookup and driver policy authorize rewriting the token. The proof uses unwind 16 and stubs formatting of the selected spelling with an empty string. All 282 checks passed (two unreachable), and both coverage probes were reached. The public-parser and header checks exercise the real formatting and inspect the resulting options and filenames.

The two fixes were compared together against their production parent `d996e501c7`. For the optimized public parser, each process performed 100 parses. Over three alternating, CPU-pinned pairs, median Callgrind guest instructions changed by +0.089% for ELF, −0.090% for COFF, +0.351% for GNU PE with two subsystem names and +0.065% for ordinary MinGW. The corrected mixed MinGW command changed by −0.192% and 64 alternating switches by −1.056%. Automatic COFF changed by +0.091% with ordinary options and −0.463% with 64 version options. A named COFF linker's parser handling the question prefix changed by −0.011%. Profiling an earlier revision showed overhead in both the version-pair parser and the ordinary option loop. Keeping the version-pair helper inline and calling the prefix normalizer only for candidate words eliminated the increase in the repeated-version workload.

On five complete single-object x86-64 links, the median guest-instruction changes were −0.009% for named COFF, +0.001% for automatic COFF, +0.002% for GNU PE, +0.001% for ordinary MinGW and −0.002% for the corrected mixed MinGW case. Both binaries were stripped debug builds, ran from the same path with a fresh output file, and used one thread with forking and incremental linking disabled. These are instruction counts. Bare-metal elapsed time remains unmeasured.

## PE stack and heap sizes across command lines and definition files

GNU PE and LLVM use different rules when a definition supplies zero. With `STACKSIZE 0,8192`, GNU ld writes a zero reserve and an 8192-byte commit. Bald previously retained the 2 MiB default reserve on x86-64 GNU PE. LLVM preserves the prior value of each zero component independently. This distinction applies to both stack and heap.

Two GNU definition files can also produce different results in the image and in the emitted definition. If the first contains `STACKSIZE 32768,8192` and the second contains only `STACKSIZE 262144`, the executable records reserve 262144 and commit 8192. The emitted definition contains only `STACKSIZE 0x40000`. Bald previously lost the inherited commit. Repeated statements within one file and merging separate files have distinct semantics. Reference comparisons exposed both differences. Running Kani on the earlier implementations independently failed the reserve assertion for the first issue and both image-commit assertions for the second.

The override proof checks every 64-bit pair of starting values, every absent, partial or complete definition, and both driver policies. The GNU merge proof starts with independently arbitrary, valid stack and heap states, including already-inherited commits, and merges a file with any pair of declarations. It checks the declared and effective values separately. Empty initial states and closure over the accumulated size state extend the one-file step to finite sequences of parsed files. The other definition fields have their default values in this proof. Both harnesses reached both coverage probes. The override proof passed 97 checks and the merge proof passed 763 (12 unreachable) at unwind four for the merge. A mutation dropping an inherited zero commit violated the stack and heap image assertions.

The writer harness runs the production header builder and writer on x86 PE32 and x86-64 PE32+, with GNU and native header layouts. It follows the DOS pointer and reads four consecutive fields at offset 72 from the optional header. The four values range independently over the full width of each format. The fixture uses a 512-byte image, no sections or custom DOS stub, and unwind six. All 1,806 checks passed (40 unreachable), with both probes reached.

The width validator proof uses all four arbitrary 64-bit values, valid fixed alignments, and empty input lists. It calls production validation for i386, x86-64 and ARM64. An out-of-range i386 request must reach the invalid-invocation constructor, and every in-range i386 or 64-bit-machine request must return success. The constructor stub checks the rejection condition and ends that path. Exact diagnostic text, return status and output suppression are covered by the executable survey. Modeling the complete error object exceeded the available memory. At unwind eight, 31,989 checks passed (2,013 unreachable) and all three probes were reached.

The executable survey compares 1,344 results against pinned lld-link, pinned LLVM MinGW and GNU ld 2.44. It covers both widths, named and automatic COFF and GNU PE selection, and named and explicit LLVM MinGW selection. It crosses repeated options with up to three definition files, checks the inventory spellings, and compares the four fields as well as GNU's emitted size statements. Another 192 cases enumerate all 16 combinations of oversized fields. The references retain the low 32 bits on PE32. Bald's established validation rejects an oversized value, names the first offending field in reserve/commit and stack/heap order, and leaves no output. PE32+ retains all bits.

```sh
cargo kani --tests -p bald-pe-definition-types --harness definition_sizes_apply_each_present_component_under_the_selected_driver_policy --harness later_gnu_definition_replaces_only_the_size_pairs_it_declares
cargo kani --tests -Z stubbing -p bald-pe-write-validate --harness only_pe32_rejects_a_stack_or_heap_size_that_exceeds_its_field
cargo kani --tests -Z stubbing -p bald-pe-write-headers --harness stack_and_heap_sizes_reach_the_four_width_specific_header_fields
python3 scripts/verify-pe-size-options.py --bald target/debug/bald --gnu-ld ld.bfd
```

For the production changes, a CPU-pinned optimized microbenchmark merged 20,000 definitions per process and applied the resulting size policy after each merge. Compared with `b49f0a938f`, median Callgrind instructions over three alternating pairs fell by 8.85%–12.21% on five scalar workloads, including zero and inherited commits. They fell by 2.71% with one excluded symbol per file and rose by 0.37% when every file populated all five lists. Skipping empty lists in the production merge removed the increase seen in the initial scalar benchmarks. These counts include constructing and disposing of the definitions.

Six complete single-object links (GNU PE with no definition, one full definition, inherited commit or zero reserve, COFF with a full definition, and LLVM MinGW with a zero reserve) used 0.001%–0.003% fewer guest instructions. These medians use three alternating CPU-pinned pairs of stripped debug binaries at the same path, fresh outputs, one thread, and disabled forking and incremental linking. Bare-metal elapsed time remains unmeasured.

### Malformed and superseded PE size operands

Pinned lld-link accepts `/STACK:bad /STACK:9`. It rejects the reverse order with `invalid number: bad`. Stack and heap retain their own final requests. If both winning values are malformed, the stack diagnostic wins in either argument order. A trailing comma in LLVM's winning operand selects the default commit of 4096. LLVM MinGW forwards its final ordinary stack and heap options into COFF and then applies explicit `--Xlink` options, including ones that came earlier in the original arguments. GNU PE diagnoses an invalid reserve immediately. These differences surfaced in a reference comparison. The corrected implementation carries pending errors in parse state, clears each on a valid replacement, and reports the winning diagnostic when the command proceeds to link. A help request after an already recognized COFF option also works in the automatic driver.

Two Kani harnesses execute the production GNU PE and LLVM MinGW handlers. Each starts with four independent arbitrary 64-bit sizes and an arbitrary explicit-option bitset. It chooses stack or heap, joined or separate syntax, and the concrete operand `0` or `2,0`. It checks the new pair, the unaffected pair, all explicit bits and the remaining argument iterator. The following token is `--entry`. Each harness passed 3,924 checks at unwind 40, with 100 unreachable in GNU and 102 in LLVM. All four coverage probes were reached. Diagnostic formatting, error destruction and host backtrace capture are outside these valid-input proofs.

The diagnostic harness starts with an independently valid or invalid request for each field, then replaces either field with an invalid request or an arbitrary 64-bit reserve and optional commit. It checks success versus rejection, the identity of the returned error, and the selected size pair after a valid replacement. This includes replacing an error while the other field still has a pending diagnostic. The proof disables host backtraces and skips destruction of superseded error objects. All 375 checks passed at unwind eight (four unreachable), with all three coverage probes reached. Reversing stack and heap diagnostic priority in a scratch build failed the returned-error identity assertion.

The 352 additional executable comparisons check overwritten and winning malformed operands in both widths and on both Bald routes for all three grammars. For successful links they compare all four encoded sizes. For LLVM failures they compare the invalid-number operand, the exit status and the absence of an output image. For GNU failures they check exit status and absence of an image. The help fixtures check successful exit, text on stdout and absence of an image.

```sh
cargo test --locked -p bald-args --test arguments -- pe_numeric_policies
cargo kani --tests -Z stubbing -p bald-args-state --harness only_the_winning_stack_and_heap_errors_reach_llvm_diagnostics
python3 scripts/verify-pe-size-options.py --bald target/debug/bald --gnu-ld ld.bfd
```


The optimized public parser was measured over 100 parses per process and three alternating CPU-pinned pairs. Compared with the parser before these changes, ordinary ELF, MinGW and automatic COFF used 0.319%, 0.153% and 0.357% more guest instructions respectively. Named COFF with ordinary options used 1.702% fewer. With 64 alternating size options the changes were −6.717% on COFF, −0.275% on LLVM MinGW and −0.646% on GNU PE. The GNU and COFF single-size workloads used 0.438% and 0.973% fewer instructions respectively.

Against the immediately preceding production binary (`28401a6a4c`), six complete links on the final fix (`4882e9745e`) changed by +0.014% for both ordinary GNU PE and GNU PE with size options, −0.105% for ordinary COFF, −0.324% for repeated COFF sizes, +0.022% for automatic COFF and −0.014% for repeated MinGW sizes. These are median Callgrind guest instructions across three alternating pinned pairs, with stripped debug executables, single-threaded links, fresh outputs, and incremental linking and forking disabled. No bare-metal latency measurements were made.


### COFF relocation, ordering and size diagnostics

Pinned lld-link reports the `/FIXED /DYNAMICBASE` conflict and continues to size validation. If both sizes are invalid it stops at the stack operand, even when the heap operand occurred first. An error limit of one replaces that second error with a truncation notice. Zero and values greater than one retain the numeric error. MinGW recommends its own spelling of the unlimited setting in the notice. An invalid size also takes precedence over the conflict between `/ORDER` and `/CALL-GRAPH-ORDERING-FILE`. MinGW help and version return before the forwarded options reach the COFF linker.

A malformed size takes precedence over a malformed or missing order file in either argument order. The executable survey compares 712 more named and automatic COFF or named and explicit MinGW invocations against pinned LLD on x86 and x86-64. Cases vary the two size operands, relocation overrides, ordering requests, diagnostic limits, and the placement of an information request. It compares the error lines in order, including the driver's limit hint, and requires a failed invocation to leave no image. Successful links compare all four size fields. The inventories supply the four COFF prefixes for the repeated limit cases.

The public parser regression exercises the original command and recovery by later flags. The reference survey also caught automatic COFF rejecting `-ERRORLIMIT:1` after slash options had selected the driver. Ordering among unrelated backend errors remains open.

The Kani harness calls the production diagnostic selector with both conflict kinds, independent stack and heap error presence, either driver hint and every 64-bit error-limit value. It checks whether a second diagnostic is present, the winning operand, and each byte of the selected literal or hint. The numeric error payloads are two distinct fixtures. Error destruction and host backtraces are stubbed. The executable comparisons exercise formatting and delivery to stderr. A separate finalizer harness checks which conflict wins when both relocation and ordering requests are incompatible. Changing the truncation condition from `limit == 1` to `limit <= 1` failed the diagnostic assertion for an unlimited invocation.

```sh
cargo kani --tests -Z stubbing -p bald-args-pe-conflicts --harness coff_size_errors_respect_conflict_priority_and_the_selected_driver_limit
cargo kani --tests -Z stubbing -p bald-args-pe-options --harness relocation_conflict_precedes_incompatible_ordering_requests
python3 scripts/verify-pe-size-options.py --bald target/debug/bald
```

Compared with production parent `4882e9745e`, commit `48434426f4` used 0.037% to 0.041% fewer median Callgrind guest instructions on six successful single-threaded, non-incremental, one-object PE links. Three alternating CPU-pinned pairs covered ordinary GNU PE and COFF, both with explicit sizes, automatic COFF and LLVM MinGW with repeated sizes. These measurements used the development linker binary and measure guest instructions. Bare-metal elapsed time remains unmeasured.

### Repeated COFF error limits and MinGW forwarding

With `/subsystem:console /errorlimit:bad /errorlimit:0` and a valid entry object, pinned lld-link emitted an image. Bald rejected the superseded operand. When the malformed limit wins, LLD reports that option using its original prefix and case. It uses the default limit while reporting subsequent relocation and size errors. For help and version, it can write the requested text to stdout and still exit with status 1. The automatic COFF path previously printed the ELF help heading. The suite now requires the COFF output-option spelling in help and rejects the GNU compatibility suffix in a COFF version banner. MinGW handles its own information requests before forwarding any COFF operands.

The limit harness exercises two successive words drawn independently from seven fixtures. It varies named versus automatic COFF handling, the prior COFF selection bit and every prior numeric limit. At each step it checks ownership, the updated selection bit, the effective limit and the exact winning malformed word. The choices cover both question prefixes, an unclaimed input, a dash option before COFF selection, two distinct invalid operands, zero, one, two and negative one. A mutation that kept an earlier invalid operand after a valid replacement failed the saved-error assertion. A separate Kani run on the unchanged COFF handler from `48434426f4` reproduced the original rejection for `/errorlimit:bad /errorlimit:0`. It chained both handler calls with the parser’s error propagation and asserted success and a final limit of zero. Diagnostic formatting returned an empty string and host backtraces were disabled. Neither result is inspected by that assertion.

A [separate precedence check](cli-option-precedence.md) starts with a failed MinGW `--image-base` and passes `/BASE:2` or `/align:2` to the production error selector. The handler verdict varies independently over success, rejection and an unclaimed word. The proof checks the surviving errors and their order. It uses distinct numeric error payloads and stubs backtraces and error destruction. The 240 link comparisons check actual conversions of the image base, section and file alignments, thread count and subsystem, including unrelated assignments, both matching orders and all four COFF prefixes.

The executable suite adds 992 comparisons on x86 and x86-64, with two Bald routes for each driver. These include empty and plus-prefixed operands, signed 32-bit endpoints and overflow, recovery in either direction, exact diagnostic lines, and the presence and kind of stdout for help and version. Failed invocations must leave no image. Successful links compare all four PE size fields. Arbitrary malformed option bytes, byte-for-byte banner text and diagnostics from unrelated backend phases are outside these bounds.

Two forwarding harnesses call the production MinGW translator. For both separate spellings, a three-byte operand starts with either option prefix, followed by a question mark and any nonzero ASCII byte. For the joined spellings, the embedded operands are fixed dash and slash fixtures and the next word can be an input or another option. Each harness checks operand consumption, the `MingwAction::Xlink` variant, the word length and an arbitrary byte position. The fixture preselects the diagnostic name and treats string formatting as unreachable. Changing the translator to rewrite a leading dash to a slash failed the byte-position assertion. The 256 forwarding comparisons exercise all four inventory spellings with direct and response-file operands. They cover a malformed option whose literal spelling appears in the diagnostic, valid limits that change the following error report, and an unknown dash option which emits a warning and permits a successful link.

```sh
cargo kani --tests -p bald-args-parser --harness only_owned_error_limits_replace_the_winning_value_and_error
cargo kani --tests -Z stubbing -p bald-args-pe-compat --harness mingw_xlink_forwards_the_selected_operand_verbatim --harness mingw_joined_xlink_leaves_the_following_word_unclaimed
cargo kani --tests -Z stubbing -p bald-args-last-wins --harness forwarded_assignment_only_replaces_a_translated_base_when_claimed_and_matching
cargo test --locked -p bald-args --test arguments -- pe_numeric_policies
python3 scripts/verify-pe-size-options.py --bald target/debug/bald
```

Complete-link measurements compared `8c23f08fa2` with `48434426f4` using three alternating CPU-pinned Callgrind pairs on development binaries. Named COFF with sixteen explicit limits used 1.712% fewer guest instructions and MinGW with sixteen forwarded limits used 0.373% fewer. The other seven links ranged from +0.000% to +0.025% (rounded). They covered ordinary GNU PE, GNU PE with sizes, ordinary COFF, automatic COFF, named ELF, automatic ELF and automatic ELF with 32 section-GC switches. All used one object, one thread and disabled incremental linking.

The optimized public parser was measured separately over 100 parses per process and three alternating CPU-pinned Callgrind pairs. An intermediate fix added 3.5% to 5.0% to ordinary parser instruction counts. Handling the parser result in place removed two copies of parser state. Comparing `8c23f08fa2` with `48434426f4`, the ordinary named ELF, COFF, GNU PE, MinGW and automatic COFF changes were +0.059%, +0.324%, −0.039%, +0.047% and +0.041%. With 64 alternating limits, named COFF used 62.244% fewer instructions and MinGW used 8.973% fewer. Automatic ELF with 64 section-GC flags used 0.025% more. These figures measure guest instructions. Bare-metal latency remains unmeasured.


### Mach-O dylib-version replacement

On arm64, `-dylib -current_version bad -dylib_current_version 4.5` produced an image with current version `0x00040500` in pinned ld64.lld. Bald at `8c23f08fa2` stopped at the superseded operand. The compatibility field had the same bug. The Mach-O option handler now consumes each operand immediately and borrows its value until the winners are known. A later spelling replaces only its own field. ld64 reports compatibility before current if both winners are invalid, even when their flags occur in the opposite order. An invalid namespace treatment takes priority over either. Bundles and executables diagnose dylib-only flags before interpreting their numeric text. A standalone `-help` bypasses version validation. The same word in operand position counts as a version. A missing final operand takes priority over earlier values. If help was requested, ld64 still writes the missing-argument diagnostic and exits successfully after printing help.

The executable survey makes 868 comparisons against pinned ld64.lld, using named and automatic Bald on arm64 and x86-64. It reads both words from the emitted `LC_ID_DYLIB`, compares ordered error text and exit status, and checks help for the Mach-O deployment option. The four version spellings come from the inventory. Histories include independent fields, same-field aliases, zero and the largest packed version, sparse components, signs and component overflow, output-kind changes, help on either side of a malformed winner and a conflicting namespace treatment. The link matrix supplies `-arch` and `-platform_version`. Four additional help comparisons use the output kind alone to select Mach-O. The survey includes each missing-operand spelling both with and without help. It checks the diagnostic severity on successful help invocations as well as on failures.

With a configured target, these diagnostics follow the version and namespace ordering above. The following section covers missing deployment targets.

The history harness selects each field and alias independently for two consecutive version options. The first value can be malformed or `1.2.3`, and the second is `4.5`. It verifies which word each option consumes, success or failure, and both numeric fields on success. A missing-operand harness starts with an existing current version and distinguishes a missing value from an explicitly empty one for all four spellings. A help harness follows `-help` as a switch and as a consumed operand, including the word after it. The numeric summary used by the history and missing-operand harnesses has five inputs. A fourth harness checks each result against the production numeric parser. Diagnostic text, host backtraces and destruction of numeric errors are outside these harnesses. Executable comparisons check the delivered messages.

Changing the production collector to retain the first occurrence with `get_or_insert` instead of replacing the winner failed the assertions for link acceptance, current version and compatibility version. Both recovery and independent rejection were reachable in the unmodified history proof. The existing backend proof of namespace, version and export-list diagnostic priority also passed on the same revision. On the unchanged Mach-O option handler from `8c23f08fa2`, a separate Kani run chained `-current_version bad` and `-dylib_current_version 4.5` using ordinary error propagation. It failed the assertion that the pair succeeds and produces `0x00040500`. That replay used the independently checked numeric summary, disabled host backtraces and ignored diagnostic text and error context. The reference comparison originally identified the mismatch.

```sh
cargo kani --tests -Z stubbing -Z restrict-vtable -p bald-args-parse-macho --harness dylib_version_aliases_replace_only_their_own_field_before_validation --harness only_a_missing_operand_discards_the_previous_version_requests --harness macho_help_is_scheduled_only_when_it_is_a_separate_option --harness numeric_summary_agrees_for_every_dylib_version_fixture
cargo test --locked -p bald-args --test arguments -- last_wins
python3 scripts/verify-macho-platform-versions.py --linker target/debug/bald
```

Optimized public-parser Callgrind measurements compared `1548ac1b59` with `8c23f08fa2` using three alternating CPU-pinned pairs of 100 parses. Ordinary named ELF, COFF, GNU PE, MinGW, automatic COFF and Mach-O changed by +0.245%, +0.216%, +0.159%, +0.277%, +0.244% and +0.432% respectively. Mach-O with one option for each field used 0.264% more instructions. With 32 alternating current-version requests it used 16.740% fewer. The largest increase among the eleven workloads was 0.496% on automatic ELF with repeated section-GC switches.

On successful one-object links with stripped development binaries, the same revisions changed median guest instructions by +0.005% for named ELF, −0.005% for named COFF, +0.020% for named Mach-O and −0.017% for automatic Mach-O. A Mach-O dylib with both explicit versions used 27 fewer instructions out of 20,596,366. With 32 current-version requests the change was −0.605%. These measurements used three alternating CPU-pinned pairs, one thread, and disabled forking and incremental linking. Bare-metal latency remains unmeasured.

### Mach-O deployment target and diagnostic order

With `-arch arm64 -dylib -current_version -help` and no platform, pinned ld64.lld reported `must specify -platform_version`. Bald at `1548ac1b59` reported the malformed version. Both failed, even with a valid object on the command line. A standalone help request succeeds. A flag at the end with no operand reports the arity error first. In an ordinary final link, the missing target then precedes namespace and dylib identity validation. The same backend check applies before cache replay when the input file selects Mach-O.

The original discrepancy came from the reference comparison. A bounded Kani replay against the previous collector failed the diagnostic assertion when the platform was absent. Moving namespace validation ahead of the platform check in the fixed collector also failed that assertion.

The Kani harness selects the driver/architecture marker and the output-kind marker independently, either namespace treatment (default or suppress), presence of a successful platform assignment, and a final or relocatable output. It feeds a malformed operand through one of the four dylib-version spellings. It checks whether the actual error is the missing-platform diagnostic and whether the backend requires an explicit target. The numeric fixture has a separate proof. The formatter stub discards dynamically formatted messages, so executable comparisons check their text and order. The proof does not cover an arbitrary sequence of malformed architecture or deployment operands.

The 192 reference comparisons use arm64 and x86-64, dylibs and bundles, named and automatic dispatch, and both empty and populated input lists when the platform is absent. It compares exit status, help, ordered diagnostics and the CPU and file type of an emitted image. The one reference-only diagnostic accepted is the trailing `missing or unsupported -arch <arch>` that pinned ld64.lld prints immediately after a missing platform, even for either supported CPU. Twelve additional Bald links inspect both header fields for inferred CPU, legacy deployment syntax and a partial link with neither target selector. Eight invocations with no target or output selectors check that a missing target takes priority over a namespace conflict or a valid dylib-only value. The input-selected cases below extend this comparison to automatic invocations with a malformed winning version.

```sh
cargo kani --tests -Z stubbing -Z restrict-vtable -p bald-args-parse-macho --harness absent_platform_precedes_a_malformed_dylib_version
python3 scripts/verify-macho-platform-versions.py --linker target/debug/bald
```

On `d82e50df2d` versus `1548ac1b59`, eleven optimized public-parser workloads ranged from −0.135% to +0.017% in guest instructions (100 parses per process, three alternating CPU-pinned pairs). Six complete-link workloads used stripped development binaries, one thread and disabled forking and incremental linking. Median changes were +0.002% for named ELF, +0.008% for named COFF, +0.207% for named Mach-O, +0.004% for automatic Mach-O, −0.003% for both dylib-version fields, and +0.012% for 32 alternating version requests. A five-pair repeat of named Mach-O alone gave +0.013% (19,796,895 versus 19,799,510). The runs on each revision clustered around two different counts. Bare-metal latency remains unmeasured.

### Mach-O dylib safety, stripping and explicit dependencies

One parser proof starts with arbitrary prior settings for application-extension safety, marking the output dylib as dead-strippable, and stripping unused input dylibs. It applies each of the four switches to the production handler. Each switch updates its own setting and leaves the following library name for positional processing.

The planner proof calls the production `strip` operation on two libraries with different use rows. The second library is live. The first may be unused, dead-strippable, autolinked, explicitly needed or re-exported, independently of the consumer’s global strip setting. The assertions check the number and order of surviving libraries and alignment with the surviving use rows. The fixture has ordinary install names, empty weak exports and an empty import-ordinal map. Weak-symbol transfer and renumbering entries in a populated map remain outside its bounds. Removing the explicit re-export exemption from the production planner made the library-count assertion fail. Both coverage probes were reachable in the unmodified proof.

The arm64 survey builds 12 providers with every combination of `MH_APP_EXTENSION_SAFE` and `MH_DEAD_STRIPPABLE_DYLIB` in pinned ld64.lld, named Bald and automatic Bald. All three linkers consume each provider across 576 bundle and dylib links. Consumer objects either reference the provider’s symbol or have no import. The program checks the consumer’s safety bit, the exact unsafe-library warning, and the ordered load commands and install names after both orders of the safety options. The fixture sets the install name to the provider’s path. With a different install name, pinned ld64.lld names the input path in the warning and Bald names the install name. Another 144 links check explicit dependencies. All three drivers retain a needed library. When stripping is enabled or the provider is marked dead-strippable, pinned ld64.lld drops an unused re-export. Bald honors the explicit re-export with `LC_REEXPORT_DYLIB`. Six additional consumer links distinguish the special install name `/usr/lib/libSystem.B.dylib` from the one-byte variant `/usr/lib/libSystem.C.dylib`. Bald retains the exact system library for its initializers. Pinned ld64.lld drops both unused providers in this fixture.

```sh
cargo kani --tests -Z stubbing -Z restrict-vtable -p bald-args-parse-macho --harness dylib_safety_and_retention_switches_preserve_independent_requests
cargo kani --tests -p bald-macho-dylib-plan --harness unused_dylib_removal_keeps_explicit_dependencies_and_aligned_use_rows
python3 scripts/verify-macho-platform-versions.py --linker target/debug/bald
```

### Input-selected Mach-O version diagnostics

On production parent `d82e50df2d`, passing an arm64 Mach-O object and `-current_version bad` to the automatic driver reported a malformed version. Pinned ld64.lld and the named Bald driver both diagnosed the missing deployment target first. A second executable comparison found that remapping a Wasm object to a Mach-O object could still send the error to the Wasm driver because the retry probed the original path. The native parser now consults the parsed positional inputs and remaps on a version error, and passes recognized format evidence to diagnostic dispatch. Successful parses and parser-only callers skip this file probe.

The executable survey checks 224 ordered diagnostic comparisons for all four version spellings against pinned ld64.lld. Inputs include loose objects, archives, mixed formats, remapped files and a framework request. The only normalized reference line is the exact trailing unsupported-arm64 message described above. Sixty further controls cover other formats, missing or opaque inputs, partial links, explicit COFF machine selection, binary data and Wasm dispatch. Four successful ELF links replace a malformed version with a valid winner and inspect the relocatable x86-64 ELF header.

The Kani fixture supplies one version operand and one positional file. It ranges over a valid and malformed winner, parser-only and linking callers, automatic or any of the four fixed frontends, native and ELF option grammars, and five detector answers (ELF, COFF, Mach-O, Wasm or unknown). The unwind bound is 32. The fixture implements the format callback, checks the positional file and rejects calls on successful parses and already selected routes. The numeric fixtures have a separate proof. Formatting, backtrace capture and error destruction are modeled. Filtering Wasm out of recognized formats made Kani fail the assertion on the published frontend. Executable comparisons check the real reader, COFF machine selection, remap application, Wasm retry and exact messages. Valid versions on an input-selected Mach-O partial link still reach the backend’s output-kind check. Proof coverage for arbitrary mixed option histories remains open.

```sh
cargo kani --tests -Z stubbing -Z restrict-vtable -p bald-args-parse-macho --harness version_failures_preserve_the_recognized_format_for_diagnostic_dispatch
python3 scripts/verify-cli-auto-handoff.py --linker target/debug/bald
```

Against `d82e50df2d`, eleven optimized parser workloads (100 parses per process, three alternating CPU-pinned Callgrind pairs) ranged from −0.019% to +0.128% in guest instructions. The standalone parser grew by 904 bytes, from 6,174,216 to 6,175,120 bytes. The stripped development linker grew by 512 bytes. Six complete-link workloads, measured in three alternating pairs with a single thread, disabled forking and disabled incremental linking, changed by +0.016% (named ELF), +0.013% (named COFF), +0.177% (named Mach-O), +0.020% (automatic Mach-O), +0.019% (both version fields) and +0.001% (repeated versions). Five additional alternating pairs for named Mach-O gave +0.019% (19,798,358 versus 19,802,097 instructions). Bare-metal latency remains unmeasured.

### ELF entry precedence at the image header

The entry-state proof above selects explicit entry, script `ENTRY`, replacement sections and LLD mode independently. The link survey compares 52 histories per driver with GNU ld.bfd 2.44 and the pinned ld.lld. Five global symbols have distinct addresses, separate from the beginning of `.text`. The survey reads each output's symbol table and `e_entry`, so a linker that falls back to the first byte or always picks the same symbol fails. It checks six joined and separate option spellings, competing CLI values, scripts on either side, and the driver defaults with replacement sections. These cases use x86-64 executables and ASCII symbols. The separate four-byte symbolic proof covers script entry bytes at handoff. Both Kani harnesses passed on this revision. Changing the explicit-entry guard to let a script overwrite the CLI entry failed the production proof on the entry source flag.

```sh
python3 scripts/verify-elf-cli-selections.py --linker target/debug/bald
```

### Default scripts and augmenting scripts in ELF

Reference links against production parent `0b98fd12a5` exposed two differences. With `-dT missing.ld -dT valid.ld`, Bald’s LLD personality linked successfully. Pinned ld.lld reported the missing first file, even though it ignored malformed *contents* in a readable first file. GNU ld.bfd 2.44 discarded the earlier default in both cases. The second difference involved a single `ENTRY(late) SECTIONS { .extra : { *(.extra) } } INSERT AFTER .text;` script. Bald’s GNU driver chose `late`. GNU’s built-in entry won in the reference ELF header. An explicit CLI entry won on both drivers.

The default-script harness runs the production collection and finalization code. Its history has two defaults and an optional explicit script between them. It varies the driver, presence of the earlier file, whether the explicit script replaced the layout, and an optional help or version request. The winner is readable. Stubs for checking readability and interpreting a script record the path and operation in order. The proof checks the result, the complete trace and a second finalization with no pending scripts. The default-script proof failed on the parent both for accepting the missing file and for skipping its readability check. The entry harness supplies one named insertion, an explicit script entry, optional replacement of the built-in layout and an optional CLI entry. It checks the resolved name and its source. The diagnostic aggregation stub asserts that the bounded history has just one error. The unwind bounds are four and eight respectively.

The executable survey adds 55 paired invocations per driver. The universal binary also runs the LLD cases with an x86-64 ELF input. A separate Wasm object with the same driver name and neutral relocatable-link flags checks that the selected executable supports automatic dispatch. Two default files independently exist, contain invalid commands or are missing. A readable explicit script can precede, separate or follow them. The checks compare exit status, output presence and the ordered names in diagnostics. Successful links match `e_entry` against five distinct symbols. Controls use a late search directory, help and version requests and an augmenting script with and without a CLI entry. This evidence covers x86-64, three default-script spellings and the tested explicit-script forms.

The mixed-script cases exposed a third discrepancy. When an explicit insertion after `.text` was combined with a directive-only replacement, Bald accepted an orphan `.text` as an anchor. GNU reported `.text not found for insert`. The production command adapter now schedules retained named insertions for resolution as soon as a script replaces the built-in layout. Two transition harnesses use an unwind bound of three. Each calls the production command adapter with one more insertion or directive-only replacement, from each combination of a previous replacement and zero or one prior named insertion. They compare the number, order, names and directions of retained anchors and the flag that schedules resolution. The prior insertion direction and inspected name byte are symbolic. The fixture has no CLI symbol definitions or output commands. Stubs check those preconditions at the symbol-order and section-index boundaries. Removing the scheduling assignment reproduced the missing-resolution failure on the transition from one named insertion to a directive-only replacement. Twelve paired invocations per driver exercise order and script type. The success cases check the entry symbol, and the rejection cases check the actual anchor name. General layout semantics, nested includes, and the ordering of independently malformed explicit and default scripts remain open.

On x86-64 Linux, three alternating Callgrind pairs compared production commit `860f2d63d4` with its parent `0b98fd12a5`. The parser executable used a release build and ran 100 parses per process. The whole-link executable used the stripped development build, one thread and one small ELF object. Each pair ran on the same CPU. The repeated LLD default now reads an additional file. These are median guest instruction counts, including process startup. Bare-metal latency was not measured.

| Arguments | Parser change | Whole-link change |
| --- | ---: | ---: |
| Ordinary LLD | +0.142% | +0.129% |
| Ordinary GNU | +0.065% | +0.117% |
| LLD single default | −0.468% | +0.134% |
| GNU two defaults | −0.392% | +0.129% |
| LLD two defaults | +3.084% | +0.152% |
| LLD explicit layout | −0.478% | +0.123% |

```sh
cargo kani --tests -Z stubbing -Z restrict-vtable -p bald-args-script-command --harness superseded_default_scripts_are_checked_by_lld_and_only_the_winner_is_interpreted
cargo kani --tests -Z stubbing -Z restrict-vtable -p bald-args-script-command --harness directive_only_replacements_require_resolution_of_retained_gnu_insert_anchors --harness a_named_gnu_insertion_uses_anchors_from_the_selected_layout
cargo kani --tests -Z stubbing -p bald-args-state --harness an_augmenting_script_preserves_the_gnu_builtin_entry_when_no_script_replaces_it
python3 scripts/verify-elf-cli-selections.py --linker target/debug/bald
```

### ELF filter and auxiliary loader names

For a shared object, each filter names a library the loader consults for the object's symbols. GNU ld 2.44 emits only the final filter. Pinned ld.lld keeps every filter, including duplicates. Both drivers keep auxiliary names in occurrence order and preserve explicit empty names. The survey reads the `DT_FILTER` and `DT_AUXILIARY` values as offsets into the linked dynamic string table. A competing pair of SONAME options checks that the string table still names the shared object correctly.

Reference invocations against production parent `860f2d63d4` exposed a diagnostic difference. Bald reported both `-f` and `-F` when just one was present and classified the failure as invalid input. With both options, GNU reports only `-F` and does so before it opens an input. LLD opens inputs first and then reports `-F` followed by `-f`, independent of argument order. At an error limit of one it replaces the second diagnostic with the truncation notice. The shared check now reports an invalid invocation. The named GNU ELF link checks the options before input discovery. The ELF backend checks the request after input discovery for LLD and automatic selection. The parse-only API continues to return the collected options when no link is requested.

The diagnostic proof symbolically chooses output eligibility, driver, presence of both option kinds, and any machine-word error limit. It compares presence, length and an arbitrary byte of the diagnostic. It uses empty strings as operands so that presence must be detected independently of name contents. Its unwind bound is three. Replaying the old combined diagnostic fails the message-length assertion.

Each driver’s two loader proofs call the production filter collector twice and the production string-table appender with two auxiliary names. They check the existing table prefix, optional SONAME, number of offsets and the bytes and terminating NUL reached by every offset. The first filter is `a`. One proof uses an empty successor and the other uses one symbolic byte from `a` through `p`. LLD includes a SONAME and GNU omits it. The preallocated string table has 16 bytes of capacity. There are no dependent shared objects, audit strings or run path. The unwind bound is four. The error-formatting and error-drop stubs panic if reached, and backtrace capture is disabled. The proofs inspect the returned metadata before destruction. MiniSAT uses uninterpreted arrays and 10 object-identity bits for these bounded heaps. The scheduled proof runner compiles the four test binaries one at a time and checks that both the duplicate and distinct-name cases are reachable for each driver. In a scratch build, reversing only the auxiliary iterator preserved both tag counts. Kani failed the comparison between a byte in the output table and the byte in the expected name.

The executable comparisons include all 64 three-option histories over two filter values and two auxiliary values. The LLD spellings exercised by the survey must exactly match the dynamic-filter forms in the ELF grammar inventory. The cases also exercise GNU short and long forms, flag-looking operands, executable, PIE and relocatable outputs, input-error priority, help, version and repeated LLD error limits. The suite runs 122 named GNU cases, 97 named LLD cases, and the same 97 LLD cases through the automatic driver. The GNU cases include all 26 three-mode histories over relocatable, PIE, shared and executable that encounter a mode conflict, with both filtee options interleaved. These cases use a single x86-64 ELF input or a missing or absent input. Runtime loader lookup, non-UTF-8 names, audit inheritance, and diagnostic priority against other option families remain open.

A mixed-mode reference probe found a second discrepancy. GNU names the active PIE or shared object when it conflicts with `-r`, independent of the two switches’ order. Bald named both when `-r` came last. On parent `8707afe46e`, Kani failed the assertion comparing the length of the actual diagnostic with the GNU diagnostic. Commit `f479e6ab40` corrects the GNU ELF transition. From any representable prior GNU ELF mode and its shared-output history, Kani checks every next output kind, the exact conflict message, preservation of state on rejection and the selected mode and history after success. The proof has no loops or modeled production calls. In three alternating Callgrind pairs, 800,000 optimized mode selections per process used identical median instruction counts before and after the fix, both for all-compatible pairs (31,410,324) and for pairs with a conflicting second request (31,110,656). This measures the transition in isolation.

The [LLD output-conflict checks](#elf-lld-output-conflicts-and-absent-inputs) below follow the filter and auxiliary requests through output-mode rejection as well as the resolved-output backend checks.

On x86-64 Linux, three alternating Callgrind pairs compared production commit `3873fefc93` with `860f2d63d4`. Each complete link used the same executable path, CPU, input object, one linker thread and disabled incremental linking. The executables were stripped development builds. Percentages are changes in median guest instructions, including process startup. Bare-metal latency was not measured.

| Link | LLD | GNU |
| --- | ---: | ---: |
| Ordinary executable | +0.001% | +0.003% |
| Shared object with filter and auxiliary | +0.001% | +0.002% |
| Rejected executable with both options | +0.013% | −3.389% |

```sh
python3 scripts/kani.py bald-elf-error-policy bald-args-output-mode bald-layout-dyn-strings
python3 scripts/verify-elf-cli-selections.py --linker target/debug/bald
```

### ELF help and version with conflicting output modes

On production parent `f479e6ab40`, `ld.lld --help -shared -pie` exited with a mode error and empty stdout. Pinned LLD 23.1.5 prints its help and exits successfully. The executable survey exposed this difference. Production commit `3cb94d33bc` removes the duplicate mode check at the end of argument collection. A link still validates its output mode after terminating information requests have been handled.

The Kani harness starts at the canonical ELF option handler. From every representable LLD ELF mode and every combination of a prior help, version or absent request and a prior short-version banner flag, it applies one of `--help`, `--version`, `-v` and `-V`. Each word is either a standalone switch or the operand of `-e`. The assertions check the next unread word, the winning request, the independent banner flag, the entry symbol when assigned and preservation of the output-mode bits. The eight word/role combinations have separate compiled calls with an unwind bound of 16. Diagnostic formatting, constructing or dropping a parser error and reading a Mach-O file list all fail the proof if reached. Backtrace capture is disabled. Both coverage probes were reachable. In a scratch build, assigning a version request unconditionally made the proof fail when a standalone `--version` followed help. Argument normalization, the outer parser’s decision to terminate and stdout are covered by the executable survey.

The survey runs 684 invocations on each of pinned LLD, the named ELF frontend and the automatic frontend. For each frontend it compares stdout byte-for-byte with that executable’s own standalone help or version, and requires success and empty stderr. Alternate invocations start with an existing output whose bytes must survive. The rest start without an output and must leave it absent. The cases exercise six mode histories, three placements and absent, valid or missing inputs, including information-looking entry operands and competing help and version requests. Short version flags are tested as terminating requests with no inputs. A separate parser regression requires the exact shared/PIE error on a continuing link. With a real input, a short version request can continue linking. Its banner when mode validation fails, and ordering multiple link diagnostics against input errors, remain open.

Before the output-conflict fix, a reference-only probe varied shared, PIE, relocatable, filter, auxiliary, GDB index, ICF and dynamic export independently on one valid object. Of 256 subsets, 207 have at least one conflict. All 1,242 pinned-LLD runs with those subsets, forward or reversed and with an error limit of zero, one or two, followed the same order. Shared/PIE comes first, followed by filter and auxiliary without shared, then relocatable with shared, GDB index, ICF, PIE and dynamic export. Shared implies dynamic export for this check. A positive limit produces a truncation notice only if another error exists. The output-conflict survey below now compares Bald against this reference behavior.

On x86-64 Linux, three alternating Callgrind pairs compared the parent and fixed stripped development executables with a single CPU, one linker thread and incremental linking disabled. Median guest instructions for an ordinary link changed from 15,696,752 to 15,696,533 (−0.001%). Rejecting the same shared/PIE link went from 13,242,595 to 13,249,074 (+0.049%). A version request with an input went from 13,212,475 to 13,212,263 (−0.002%). These counts include process startup.

```sh
python3 scripts/verify-elf-cli-selections.py --linker target/debug/bald
```

### ELF LLD output conflicts and absent inputs

On parent `3cb94d33bc`, a valid object with `-pie -F x -r -f y` produced only a generic mode error. Pinned LLD reports the filter, the auxiliary and then the partial/PIE conflict. Commit `32fcd6a4da` collects all active messages at both points where Bald can reject the output request. On a named or automatic ELF link without inputs, an earlier output conflict could also mask `no input files`. Commit `8c9fdc5e2b` gives the empty invocation its own diagnostic before collecting mode errors. Parsing options without requesting a link still reports incompatible modes.

Kani checks the reporter with independent shared, PIE, partial, filter, auxiliary, GDB-index and explicit export requests, four ICF states and any machine-sized error limit. Empty filter and auxiliary names witness actual option presence. An independent bit mask identifies the diagnostics that remain due. Every emitted message must match the next required one in length and at an arbitrary byte. The limit can leave a suffix only if exactly one truncation notice accounts for it. The input-presence proof varies a direct file, a library, just-symbols input and a pending script startup independently for an option parse or link. It uses the shared/PIE/partial conflict and checks whether the caller receives one missing-input message or all four mode diagnostics. Both proofs use an unwind bound of ten. Dropping shared output’s implicit export requirement in a scratch reporter failed the emitted-count and truncation assertions.

Two further harnesses exercise the actual option finalizer and output-kind resolver for partial PIE with both filtee options, an input record and unlimited errors. GDB index is enabled in one harness and disabled in the other so each reaches a different rejection point. Each checks the length and an arbitrary byte of the complete error string, including the newlines. The input file is a parser record and no filesystem access is modeled. The captured error remains live during inspection. Reaching its destructor fails the proof and backtrace capture is disabled. The cases run separately with an unwind bound of ten, MiniSAT, uninterpreted arrays and 12 object-identity bits. Checking both phases and two limits in one formatting harness exceeded local solver memory. The reporter proof covers the whole error-limit range. Replaying the two calls from parent `3cb94d33bc` against the unchanged underlying mode and parser-state implementations failed the message-length assertion. The original discrepancy was found by reference comparison.

The executable survey exercises every subset of the eight switches, in forward and reverse order on one x86-64 object. It compares limits zero, one and two on all 207 rejected subsets and checks the ELF file type on the 49 accepted subsets. Three additional histories replace earlier PIE, GDB-index, ICF, explicit export and error-limit choices. Fifteen invocations exercise an absent input with option and script variations. A sixteenth supplies the sole input via `--just-symbols`. Every rejection must leave the pre-existing output bytes intact. Another 28 cases check the catalogued output-kind and PIE spellings, GDB-index and ICF switches, export toggles, and separate and joined error limits. The survey compares the exercised spellings and operand forms with their grammar rows, so an addition to these groups requires a case. The same 1,387 cases run on pinned LLD, named Bald and automatic Bald.

The missing-input property concerns the absence of an input source. An operand naming an unreadable file or a missing library is a different case. With an unreadable input and a mode conflict, Bald can still report the mode error before the input error. The following section covers version output when the parser rejects a link.

Three alternating Callgrind pairs compared `3cb94d33bc` and `8c9fdc5e2b` on one CPU, with a stripped development executable at the same path, one thread, no forking and incremental linking disabled. An ordinary ELF link went from 15,697,555 to 15,697,845 median guest instructions (+0.002%). A partial link went from 15,158,631 to 15,158,860 (+0.002%). The shared/PIE rejection changed by +0.019%, the partial/PIE rejection with both filtee options by +0.040%, and the empty link with conflicting modes by +0.010%. The measurements include process startup. Bare-metal elapsed time remains unmeasured.

```sh
python3 scripts/kani.py bald-args-native
python3 scripts/verify-elf-cli-selections.py --linker target/debug/bald
python3 scripts/check-cli-proof-coverage.py
```

### Version ownership on rejected ELF and Wasm links

On production parent `8c9fdc5e2b`, a named ELF link with `-v -r -pie entry.o` returned the expected error but lost its version banner. With a Wasm object, `-v --version --section-start=.x=q` could print *both* the ELF and Wasm banners before the automatic driver reported the unsupported Wasm option. Comparing the executables exposed both problems. Commit `1271924753` retains a pending ELF banner until the runtime has selected the frontend. The Wasm parser emits its own short version after confirming the input format and before reporting collected option errors.

The Kani harness starts at the production version handlers with independent short and long requests, an optional positional file, an optional symbol-only input, and an optional malformed address. It varies the explicit and detected formats over all four backends and the unspecified case. The Wasm callback can accept or decline. A request without a positional file can terminate with a banner; a rejected link can forward its pending text to the native diagnostic handler only if native owns the outcome. The proof checks which callback runs and whether it probes or uses an already detected Wasm format. It uses a one-byte banner, an unwind bound of four, and no filesystem. Actual format detection, writes to stdout or stderr, and long-version termination after successful option collection are covered by executable checks. Removing the pending banner from the native rejection callback failed the exact-text assertion. The original proof reached all four coverage cases.

The executable survey runs 244 invocations plus per-driver version controls, using pinned LLVM LLD 23.1.5, named Bald and automatic Bald for both formats. Each expected banner must equal that driver's entire single-line control. The ELF and Wasm controls have different text. Every rejection and terminating information request must preserve a pre-existing output. The survey also inspects real relocatable images and checks a version spelling consumed as the entry operand. In particular, ELF rejects `-r -E` while Wasm writes an object for the very same switches. Bald's stream conventions have separate checks: a successful Wasm link to stdout sends its short version to stderr, and an otherwise successful ELF link rejects the competing text and image outputs before printing either.

The scope begins when native option collection returns its state. Earlier native grammar errors can still suppress an ELF version, for example `ld.lld -v --bad entry.o`. The reference also uses different wording for some malformed addresses. Those diagnostics are checked for backend ownership rather than identical wording.

A second rule distinguishes a positional filename from inputs created by options. On `1271924753`, `ld.lld -v -lmissing` tried to resolve the library. Pinned LLD prints its version and exits successfully. The same difference appeared with a script supplied through `-T` whose `INPUT` directive contributed a file. The reference comparison exposed the library case. A Kani harness generated up to three ordered records from positional files, native paths, libraries and script-generated files. The parent failed the assertion that a short version continues exactly when a positional file is present. Commit `18cef5e413` uses the existing direct-input marker for ELF LLD and lets the automatic driver probe a library-only request for Wasm. The final checker reserves three slots, appends one of those four record kinds at each step, and checks every nonempty prefix. The companion handoff proof covers zero records. Checking the same histories with independently skipped insertions exhausted solver memory. The fixed-length prefix formulation passed in 43 seconds with an unwind bound of five and both coverage probes reached. It compares the terminal reply and the banner carried forward on a continuing link.

The follow-up survey runs 152 invocations plus version controls. It reads both terminating version spellings and both continuing spellings from the Wasm inventory and exercises them across the named and automatic frontends. It compares two forms of library selection against real ELF and Wasm archives, an absent library, a script supplied as an option and the same script supplied positionally, a symbol-only input, and non-UTF-8 positional paths before and after library selection. A positional path with a mode conflict must fail. A library-only request must preserve the prior output and produce the winning driver's single-line version, including when only an archive identifies Wasm.

Three alternating Callgrind pairs compare `8c9fdc5e2b` with `18cef5e413` using stripped development binaries at the same executable path, a single CPU, one thread, no fork and incremental linking disabled. Counts include process startup.

| Invocation | Median guest instructions, parent | Median guest instructions, fixed | Change |
| --- | ---: | ---: | ---: |
| Ordinary ELF link | 15,718,195 | 15,720,099 | +0.012% |
| Partial ELF link | 15,177,721 | 15,178,336 | +0.004% |
| Shared/PIE rejection | 13,252,594 | 13,253,105 | +0.004% |
| ELF short version with partial/PIE rejection | 13,270,867 | 13,272,783 | +0.014% |
| Automatic Wasm short version with partial/PIE rejection | 13,460,076 | 13,460,771 | +0.005% |
| Short version and partial link with 64 libraries before the positional object | 25,111,933 | 25,116,916 | +0.020% |

The ordinary and partial link counts vary between repetitions by more than the observed change in their medians. These measurements cover guest instructions on this host. Bare-metal elapsed time remains unmeasured.

```sh
python3 scripts/kani.py bald-args-native
python3 scripts/verify-elf-cli-selections.py --linker target/debug/bald
python3 scripts/check-cli-proof-coverage.py
```

### Missing inputs, error limits and ownership of a previous output

On production parent `18cef5e413`, an ELF LLD invocation with `-w entry.o absent-one.o -l absent absent-two.o` printed only the last failure. A missing first file could also stop automatic detection before a later object selected its backend. Comparison with the pinned linker exposed the reporting difference. Production commit `bfec6634fc` routes missing ELF inputs through the real input reader and applies the final error limit to the ordered failures. An automatic LLD invocation continues looking for format evidence after an unreadable header. Fixed-target and informational probes retain their original stopping rules.

An executable check of the new routing exposed a second problem. An automatically selected Mach-O or PE backend could remove a previous image before writing any output. The runtime had cleared the ELF LLD defaults after recognizing the object and then applied GNU ld’s failed-output cleanup. Production commit `f7501e1026` keeps that cleanup out of the input-selected PE and Mach-O paths. Explicit GNU ld behavior has a separate executable control.

- **Error reporting.** The Kani harness supplies eight ordered success or failure results and any machine-sized limit to the production reporter. It checks the exact visible prefix, error identity, callback order, presence of the truncation notice and the number of results the reporter consumes. Zero is unlimited. A positive limit exactly equal to the number of failures preserves the last original error. Only a further failure warrants a notice. The unwind bound is ten. The proof begins after input expansion and makes no bound on the work already done to read files.
- **Driver selection.** The second harness calls the production detector with two unreadable files and one representative ELF, COFF, Mach-O or Wasm object, in each possible object position. It varies the LLD and open-target settings and whether the object is binary payload. It checks the selected format, the presence of ELF architecture evidence, the first unresolved path and the number of headers read. It models header I/O, uses the real header classifier and runs below the parallel header threshold. The unwind bound is twelve. All three coverage probes in each harness were reached.
- **Real links.** Seventy invocations each on pinned LLVM LLD 23.1.5, named Bald and automatic Bald compare ordered stderr lines, exit status, stdout and preservation of an older image. The cases move the valid object between missing files and a missing library, vary warning suppression or promotion, repeat the error limit, and exercise two-thread runs with 15 through 21 missing files at selected boundaries. Twelve additional invocations identify the selected backend using four distinct diagnostic sequences. Six controls check previous-output behavior across the four pinned LLD drivers, system GNU ld and Bald’s GNU personality.

Disabling the finite-budget cutoff in a temporary mutation failed the Kani assertion that the terminal result identifies the last visible error before the notice. The production run passed all assertions and reached the exact-budget and truncated cases. The reference survey on the parent also failed on the hidden errors under `-w`.

Three alternating Callgrind pairs compared stripped, no-LTO development builds of `18cef5e413` and `f7501e1026` at the same path on one CPU, with one thread, no fork and incremental linking disabled. The counts include startup.

| Invocation | Parent median instructions | Fixed median instructions | Change |
| --- | ---: | ---: | ---: |
| Named ELF link | 15,717,406 | 15,718,420 | +0.006% |
| Named partial ELF link | 15,179,808 | 15,178,275 | -0.010% |
| Automatic ELF link | 15,774,785 | 15,775,985 | +0.008% |
| Named ELF link with two missing files | 13,281,802 | 15,749,845 | +18.582% |
| Valid ELF object, two missing files, quiet with limit one | 14,812,498 | 15,913,205 | +7.431% |
| Automatic partial Wasm link | 13,788,302 | 13,789,291 | +0.007% |

The two error paths do more work. They reach the ELF reader, which can report both ordered failures or prove truncation by observing the second one. These measurements are guest instruction counts on small fixtures. Bare-metal elapsed time remains unmeasured.

A separate phase-ordering gap remains. With `-r -pie absent.o`, pinned LLD reports the missing file and Bald reports the incompatible output modes. The bounded reporting proof starts after the inputs reach the ELF reader. It does not prove that every rejected CLI invocation reaches that reader.

```sh
cargo kani --tests -Z stubbing -p bald-args-diagnostics --harness elf_input_errors_keep_command_order_and_only_limit_a_nonempty_suffix
python3 scripts/verify-elf-cli-selections.py --linker target/debug/bald
python3 scripts/verify-cli-auto-handoff.py --linker target/debug/bald
```

### ELF writer selection and input-diagnostic precedence

The writer checks cover GNU ELF, named ELF LLD and automatic ELF. A Kani harness calls the production `ParseState::finish_output_format` with two explicit script directives. Each names binary or ELF output. The final CLI state is independently absent, ELF or binary. The first script directive supplies the script target. GNU uses an explicit CLI request in preference to that directive. LLD keeps script-selected binary output even when the CLI names an ELF format. Both drivers honor an explicit binary request. The harness also checks the remaining native script target. The unwind bound is nine. The harness models UTF-8 validation for the two exact ASCII names and disables diagnostic backtrace capture. Its scope starts after parsing the directive and the CLI operand and ends before writing sections.

All three coverage probes passed. Reversing the production traversal of format events made Kani reject the resulting writer or retained native target. Restoring the original traversal gives the verified production source.

The executable survey supplies the complete arguments. It uses two separately named scripts, all four ordered script-format pairs, and both joined and separate winning CLI spellings. An invalid earlier operand may be superseded. The command-line options can come before or after the scripts. The check reads the output file and requires either the exact six assembled bytes, or an ELF executable containing those bytes in its sole text section. The 500 invocations use system GNU ld, pinned LLVM 23.1.5 ld.lld, both named Bald drivers and the automatic driver for LLD. Three-name script formats, different endiannesses, dynamic images and relocatable raw output are outside this proof.

The original input-precedence survey exercised 14 histories with `-r -pie` on either side of their inputs and error limits of zero, one and two. The independent expectations require each ordered diagnostic, exit code, empty stdout and preservation of a previous output. Malformed positional scripts and missing files, libraries and symbol-only operands precede the mode conflict. A duplicate strong definition follows it. An invalid winning `--oformat` can contribute a diagnostic *alongside* a missing-file error, and both consume the same error budget. The commands below check the writer survey, the independent reference contract, and both Bald drivers.

```sh
python3 scripts/verify-elf-cli-selections.py --linker target/debug/bald
python3 scripts/verify-elf-input-precedence.py
python3 scripts/verify-elf-input-precedence.py --linker target/debug/bald
```

Before the fix (`f7501e1026`), pinned LLD passed 84/84 cases. Named Bald and automatic Bald each passed 18/84. The 66 failing invocations per driver include variations of the same precedence defects. Replaying only the first file error cannot satisfy the shared error budget or the ordering of a missing `--just-symbols` operand relative to other missing files. Another case exposes a separate loss of information: with a valid object and `--oformat=binary -r -pie`, Bald suppresses the PIE request before resolving the conflict and reports a raw-relocatable format error. The ordinary and repeated-script writer checks above use valid executable modes.

### Reading ELF inputs before rejecting output modes

At production commit `4ed737bb28`, the ELF reader opens ordinary files, libraries and positional scripts for commands rejected by these output-mode checks. It replays script search directories and reports symbol-only inputs at their command-line positions. An invalid final format enters the same error budget ahead of those inputs. A mode conflict is reported only if input reading succeeds. This happens before symbol resolution and output creation. A long version request prints the banner and stops before reading inputs. With a positional input, a short version request prints the banner and continues to the read.

The Kani harness calls the diagnostic policy that the driver uses. It covers all ten interleavings of two ordinary input results and three symbol-donor results, any success or failure at each position, both diagnostic phases and any `usize` error limit. The oracle walks the original argument positions to check every emitted error, the returned error and the truncation notice. The unwind bound is nine. All 637 Kani checks passed or were unreachable, and all three reachability checks passed. Changing the donor comparison from `at <= position` to `at < position` failed the assertion comparing the emitted error with its expected argument position. The property begins with input-read outcomes. Filesystem lookup, object parsing, and histories longer than the stated bound are outside this proof.

The executable check grew to 180 cases per driver. It also covers shared/PIE conflicts, relocatable output with shared output, ICF, GDB index or exported symbols, tied donor positions, sysroot-relative and positional script library searches, and short version, long version and help requests. Pinned LLVM 23.1.5, named Bald and automatic Bald each passed 180/180. Every case checks the status, stdout, ordered diagnostics and the bytes of a pre-existing output. The malformed-script comparison requires the filename and offending directive, allowing each linker's own wording.

Whole-process Callgrind compared the production fix with its parent on three alternating pairs of stripped debug builds, with one CPU, one worker, forking off and incremental linking off. The four successful outputs were byte-identical. Median instruction changes were +0.023% for a named ELF executable, +0.007% for relocatable ELF, −0.007% for automatic ELF and +0.007% for relocatable Wasm. Rejecting `-r -pie` with a valid object cost 2.909% more instructions. With a missing object it cost 0.730% more. Both commands now perform the required input read.

The first comparison left the previous binary's output cache in place. The two-missing-file and limited-error cases showed increases of 7.524% and 7.463%. A separate profile placed the extra work in cache checking and decoding. Repeating those cases with the cache empty before every invocation gave +0.004% for each. Seeding each cache with the same binary about to be measured gave +0.004% and +0.005%, respectively. These are instruction counts for the stated fixtures. Bare-metal elapsed time has not been measured here.

### COFF image base and protection switches

The workspace runs each parser proof in its own integration-test binary to bound compiler memory. Five parser proofs start with independent large-address, high-entropy, NX, DLL and image-base requests. Together they apply eight literal slash options to the production COFF handlers. Each option must be accepted and change only its own request. The DLL request must set both the output mode and its explicit-option marker. The previous base spans every optional 64-bit value. The new base operand in the base proof is the literal `0x22000000`. Each harness uses a default unwind bound of two. The workspace runner allows 24 iterations for bytewise comparisons, ASCII conversion, searches and numeric parsing. Unwinding assertions check the bounds. Reaching diagnostic formatting or dropping an error for a valid switch fails the proof. For the large-address and high-entropy cases, a Kani stub checks the delimiter and recognizes the four literal inputs to the standard library's `split_once`. It returns slices of the original word. Any unexpected word or delimiter fails the proof. A separate harness compares all four results with the actual standard library. The production handlers still perform case conversion, parse the value and update parser state. The link survey exercises mixed-case spellings.

The writer proof starts at the other end of the handoff. It runs the production header builder and writer with every representable base, every 16-bit set of extra COFF file characteristics and independent protection flags. It decodes the complete file-characteristics word and the base at the PE32 or PE32+ offset in a 512-byte, sectionless header. It covers native and GNU layouts on i386 and AMD64. Both cover goals were reachable. Truncating the PE32+ base to its low 32 bits in the production writer made Kani fail the decoded-base assertion. The CLI-to-writer composition is exercised by real links.

The survey links a COFF object containing a relocatable pointer for each architecture. It tries the empty history, every single and ordered pair of nine switch values, and all 24 orderings of disabling large addresses, requesting a DLL, setting the base and disabling NX. Each of the 115 histories runs on i386 and AMD64 with pinned lld-link, named Bald and automatic Bald. The survey checks five fields independently and requires its option spellings to match the five families in the COFF inventory.

For an AMD64 executable with `/largeaddressaware:no` and no explicit base, pinned lld-link selects `0x140000000`. Bald selects `0x400000` so 32-bit absolute relocations can represent addresses in the image. Both use `0x180000000` for the corresponding DLL, and an explicit base takes precedence. The survey checks these values directly. Its two concrete bases fit both image widths. It does not exercise definition-file overrides, GNU automatic base allocation or malformed operands.

Whole-process Callgrind on the existing production binary counted 14,568,025 guest instructions for the named COFF driver and 14,591,512 for automatic Bald on one AMD64 DLL link with an explicit base, NX disabled and large addresses disabled. Each used one worker with caching, incremental linking and forking disabled. This provides a cost sample for the path. The verification change touches tests, verification tooling and documentation.

### ELF library candidates and native script filenames

For a named library, search each directory in command-line order. Dynamic mode tries its shared object before its archive. Static mode only tries the archive. An exact namespec beginning with a colon makes one probe per directory in either mode. UTF-8 and native filenames now share these candidate shapes and the ELF directory probe. The native path also tries the configured default directories once after the explicit directories are exhausted.

The order harness covers all 64 availability patterns across two directories and three possible filenames per directory. It compares every probe up to the first hit and the result on a miss. The native exact-name harness calls the actual ELF path builder for two nonempty relative directories, both static modes, every availability pattern and each final byte from 0x80 through 0xff in a rooted namespec. Its assertion admits redundant POSIX separators. Substituting the old native operation, `dir.join(file)`, fails the directory-prefix assertion. These properties model probe results. They do not model filesystem permissions, relative traversal components, archive parsing or target compatibility.

The GNU executable survey covers all 16 shared-object/archive layouts in two directories, both orders and both search modes. An opposite-mode word is claimed by `-o` before the library and appears as a free option after it. Each provider returns a different exit status. GNU ld and named Bald produced the expected statuses and missing-library diagnostics on 128 invocations. The script survey uses an exact absolute-looking name, both UTF-8 and non-UTF-8, with an archive at that absolute path and zero, one or two eligible providers under the search directories. Pinned LLD, named Bald and automatic Bald agreed on all 48 invocations. The previous Bald selected the outside archive on the native-byte miss. The raw-name evidence covers quoted ELF script operands. Direct non-UTF-8 `-l` operands are still unsupported by Bald's argv parser.

### Operand ownership in reproduction archives

The native parser hands its selected driver to both dispatch and the archive writer. The writer borrows the head and operands of each group from the original argv. It uses the frontend's production operand count to find the next head. Native and Wasm positional tails carry the remaining input slice. Archive dependency discovery and response-file rewriting use the same groups.

Five Kani harnesses exercise GNU ELF, GNU PE, LLVM ELF, MinGW and Mach-O with the four-word command line `-o VALUE -L NAME`. Both operands independently range over seven spellings, including capture controls, the delimiter and the empty string. The checks require both original string slices to remain attached to their heads and the iterator to stop at the end. A separate Wasm harness checks a claimed export value followed by an unclaimed delimiter and two literal filenames. Two positions independently range over six spellings. The proof compares the tail slice by identity. Setting the output option's claimed length to zero makes the ELF assertions fail.

The executable survey uses named drivers, plus automatic selection for ELF and Wasm. It hides the original source directory before replaying the resulting archive with Bald and the reference linker. Each replay must produce the same bytes as its own direct link. Of 86 shared-syntax cases, the prior production revision failed 57. Another six cases exercise Bald's Wasm literal tail, where LLVM needs an explicit relative filename. The check inspects the saved operand and relocated input, and compares direct and replayed modules on each linker. These cases cover the tested output and symbol operands. They do not establish the rewrite semantics of every path-valued option, every multiword option or arbitrary response-file quoting.

Run `python3 scripts/verify-repro-operand-ownership.py` for the proofs, build and archive comparisons.

### Mach-O multiword operands in a reproducer

For `-sectcreate __DATA input.o chunk`, the archive must retain the section name `input.o` even if a positional object has that same name. Only `chunk` names a file in this option. Previously, replay looked up both names in the archive path map. The same distinction applies to `-segcreate` and `-sectorder`. The other thirteen Mach-O options taking two or more separate words have only literal operands. A grammar check requires a replay policy and a survey case for every compound spelling.

One Kani harness calls the production classifier and rewrite method. It ranges over all sixteen heads, each valid operand position, four operand strings (including the empty string and `--`), and a hit or miss in the relocation callback. It checks whether lookup happened and the identity of the borrowed string returned. The unwind bound is 24. Making literal operands call the resolver again fails the lookup assertion.

The archive survey covers eighteen invocations each on named and automatic Mach-O. They include one case where segment, section and input file share a spelling and another with `--` as a section name. The survey inspects the saved response and checks both Bald and pinned ld64.lld against their respective direct-link bytes with the original inputs hidden. For section creation it reads the named section and its contents from each direct image. For obsolete or ignored options the checked property is preservation during replay. This proof covers operand roles after grouping. It does not establish the effects of all Mach-O options on the final image.

### Source of the selected native entry point

The shared native parser and its backend handoff carry a single entry value. The alternatives are the driver default `_start`, the GNU replacement-script fallback `start`, an explicit CLI name, and a script symbol stored as bytes. Selecting a default requires no name allocation. ELF uses the bytes unchanged. PE and Mach-O consume text. The ARM Thumb request remains an independent address modifier.

The Kani transition starts in each of the four alternatives, including a script name containing any one byte. The new operand is empty, the previous CLI name, an option-looking name, or any single Unicode scalar. Both GNU and LLVM empty-operand rules and the unconditional explicit setter are exercised. The harness checks provenance, length and every returned byte at an arbitrary in-range index on both backend accessors. The unwind bound is eight. A failing stub for the UTF-8 check verifies that an overwritten script name cannot reach text conversion. The production selection and name accessors run unchanged. An unconditional reset for an empty GNU operand fails the provenance assertion. The script-entry harness separately covers script symbol bytes up to length four, including invalid UTF-8.

The ELF survey reads the address from the executable header and matches it to the chosen symbol or zero. Named GNU, named LLD and automatic LLD run 132 histories apiece. They cover CLI spelling, earlier and later names, an empty winner, object layout and script entry selection. For Mach-O and PE, two entry functions contain different immediates. The survey follows LC_MAIN or AddressOfEntryPoint to the instruction bytes on disk. It checks 88 finished images from named and automatic Bald, pinned LLVM and system GNU ld. The latter survey covers repeated nonempty requests for Mach-O, COFF, MinGW and GNU PE. The entry field alone does not establish which code is selected by other image modes or linker-supplied CRT entry points.

## Entry omission and symbol roots in COFF

In LLVM COFF mode the final `/entry:` operand supplies the root symbol, even when an earlier or later `/noentry` suppresses the DLL's header address. Comparing executables exposed a case the previous parser rejected too early. With `/entry: /noentry /entry:present`, LLVM links the DLL with a zero entry address. With a winning empty name LLVM diagnoses a missing entry symbol after input opening. Under Bald's native and `link` personalities, a named entry after omission re-enables the header entry and an empty slash operand is diagnosed immediately.

The Kani parser harness failed on the previous implementation when the first of two requests was empty. It checks two literal prefixes, a final named operand, the explicit symbol bytes and acceptance. Error rendering and backtrace capture are stubbed. The separate transition harness covers all five request states, all five next operations and both personality rules. It checks the resulting omission decision, winning-name validity, and whether another name can recover the history of an earlier omission. Reversing the personality case in a disposable build fails these assertions. This proof covers request histories by their state. Tokenization and file handling have separate bounds.

The executable survey reads the instruction at the PE header entry address or requires a zero address. It enumerates histories of zero through three options drawn from two defined names, an undefined name, an empty name and omission, with x86 and x86-64 objects, DLLs and executables. Additional links put the named root in an archive whose member has an undefined dependency. Superseding that root avoids extracting the member. The MinGW cases use both joined and separate entries, including an empty name that suppresses the entry.

## Releasing a disabled ELF section-collection report

The previous parser could disable a report while retaining the path used by the output-conflict check. In an LLVM ELF link, `--print-gc-sections=/dev/stdout --no-print-gc-sections -o -` then rejected an image destined for stdout. The reference linker writes the image. The parser and backend now share one of three destinations for this report. Disabling it removes the file path, and a path is allocated only for a named file.

The operand proof covers the empty word, a dash, a stdout alias and any single Unicode scalar. It checks which destination is active and every byte of a named path. The disable proof starts in each destination, including a regular file and a stdout alias. It calls the production flag handler and checks that it releases the name, preserves the independent collection flag and leaves the following positional input for its caller. The executable survey checks every ordered pair of six LLVM and two GNU report forms with collection enabled and disabled. On POSIX it also disables each of three stdout aliases using both LLVM forms and compares the stdout image with one written to disk.

The surveys passed 2,556 COFF and MinGW links and 184 ELF report links, including the disk-image controls. The reference binaries were LLVM 23.1.5 and GNU ld 2.44. Kani also rejected the previous ELF parser on the stale file path assertion. The x86-64 resolved `Args` size fell from 5,264 to 5,256 bytes, with eight-byte alignment.

Across 22 optimized small-link fixtures, three alternating Callgrind pairs per fixture compared the parent production binary with both fixes. The output bytes matched in every pair. Median instructions changed by −0.3663% for the disabled ELF file report, −0.0335% for the active file report, −0.0228% for an ordinary COFF entry, +0.0158% for a named entry following omission, and +0.0428% for repeated COFF entry and omission. The full range was −0.3663% to +0.0428%. Both builds used the same compiler and release settings with default features and LTO disabled. These measurements include process startup and do not measure large-link elapsed time.

```sh
cargo kani --tests -p bald-args-pe --harness every_coff_entry_transition_preserves_the_winning_name_and_omission_rule
cargo kani --tests -Z stubbing -p bald-args-common --harness a_gc_report_operand_selects_one_destination_and_preserves_the_named_path
python3 scripts/verify-coff-entry-resolution.py --linker target/release/bald
python3 scripts/verify-elf-gc-report.py --linker target/release/bald
```

## Time-trace and separate-debug destinations

Two executable comparisons changed the side-output rules. With a winning bare or empty `--time-trace` and `-o -`, ELF LLD, lld-link and ld64.lld write the image to stdout and the trace to `out.time-trace.json`. The previous Bald wrote `-.time-trace.json`. With `-o ./-` or `-o sub/-`, the dash names a regular file, and its trace keeps that filename. With `--separate-debug-file=named --separate-debug-file -o new.bin`, mold 3.0.0 writes `new.bin.dbg`. The previous Bald retained `named`; a winning empty joined value could even attempt to open an empty filename. Both resolution assertions failed on the first typed implementation, which preserved the previous CLI behavior.

The native and Wasm frontends now share a destination type. Only a nonempty operand can create a named destination, and an empty operand selects the default. The final output path supplies the default stem after option parsing. Resolving the trace for a Wasm link borrows an explicit name. Handing the path to a native backend moves its allocation. Only an explicit split-debug name goes through the debug-path rebasing callback. A named trace previously stayed in the logical directory even when the image was under a link chroot. Native finalization now resolves the trace against the logical output name and rebases it once, alongside the other report paths. Four combinations of explicit and derived debug and trace names check the contents of both directories on disk.

The Unix Kani transition harness starts disabled, defaulted or named, and applies another bare or named request or preserves the prior state. A new explicit name ranges over every Unicode scalar. The image is an exact dash, a relative path to a file named dash, or a five-byte filename with an arbitrary native byte before its extension. A symbolic byte position checks the full resulting path, and pointer identity checks borrowing and transfer of named storage. Classifying every pathname ending in a slash and dash as stdout fails the byte assertion in a disposable build. A second harness passes an empty or option-looking word to the production handler for `--time-trace-file` and checks the following positional input and the independent debug destination. Calls that open a symbol list or section-ordering file fail the harness if reached. Error formatting and error destruction also fail if reached, and backtrace capture is disabled.

The executable survey now covers 1,097 links. With `-m i386pep`, the automatic program uses GNU PE rules. Both it and the explicit `ld.bfd` flavor create the file `-` for `-o -`, so the derived trace is `-.time-trace.json`. The LLVM MinGW flavor streams the image and derives `out.time-trace.json`. The old survey assumed streaming for every driver. The checks use the literal dash behavior of GNU MinGW ld 2.44 and pinned LLD, with trace naming supplied by Bald's extension.

The survey checks the exact set of files, a complete duration event in Chrome trace JSON, and the destination of image bytes when stdout is involved. It covers repeated output options, inferred filenames, distinct named files, and independent trace and debug requests. Split-debug links read the DWARF section in the side file and compare the basename and CRC recorded in the image's `.gnu_debuglink` against that file. ELF, Mach-O and COFF trace links use pinned LLVM as their reference. The MinGW and Wasm trace options are Bald extensions. Mold supplies the reference for the separate-debug-file histories.

The resolved x86-64 argument structure stayed at 5,256 bytes with eight-byte alignment. On this target `SideOutput` and `PathBuf` both occupy 24 bytes. On 27 small links the previous and updated release binaries produced byte-identical images in three alternating Callgrind pairs per fixture. Median instructions changed by −0.0489% to −0.0006%. Default ELF tracing changed by −0.0062%, replacing a named trace by −0.0006%, default split debug by −0.0070%, named split debug by −0.0063%, and named Wasm tracing by −0.0083%. The builds used the same compiler with default features and release LTO disabled. These figures measure instructions from startup through a small link. Large-link elapsed time and total verification speedup remain unmeasured.

```sh
cargo kani --tests -Z stubbing -p bald-args-common --harness trace_and_debug_requests_resolve_against_the_final_image_or_keep_the_named_path
python3 scripts/verify-cli-side-outputs.py --linker target/release/bald --mold mold
```

## PE data auto-import

At `f766c2b356`, Bald linked a MinGW refptr to DLL data with `/auto-import:no /lldmingw`. Reversing the options produced an undefined-symbol error. LLVM 23.1.5 reported an undefined symbol in both orders. Source inspection identified the discrepancy. Linking the same object and import library confirmed it, including the provider and symbol recorded in the old Bald executable.

The parser now represents the request with `Option<bool>`. An explicit switch replaces the prior request. Selecting MinGW mode fills an unset request and preserves either explicit choice. GNU archive discovery can still find a needed import on demand. The writer and incremental-link checks share the predicate for eager imports.

Kani exercised the production COFF handler from every prior request, with an optional explicit enable or disable, MinGW mode selection on either side, and either value of the independent runtime relocation flag. It checked the winning request, the backend's eager-enable decision, the dialect flag and preservation of the relocation flag. Both cover goals were reachable. Restoring the unconditional enable in a disposable build failed the winning-request assertion. A native test also calls the raw GNU PE handler for all 144 combinations of switch, prior request, relocation setting, GNU or LLVM grammar, known or unknown x86 emulation, and presence of an earlier PE option. The iterator panics on any attempt to read the following word. Each case checks the winning request, eager-enable decision, preservation of the relocation setting, and which spelling will be used for a later emulation diagnostic. Other parser fields start at their defaults.

The x86-64 survey linked a reference that requires data auto-import and a control that explicitly names the import address table slot. Each successful image had to import `datum` from `provider.dll`. Each expected failure had to report an undefined or unresolved symbol naming `datum` and leave no image. The histories included up to three switches, an interleaved input and forwarded MinGW options on both sides of a direct option. All 217 links passed, including 79 reference links with LLD 23.1.5 and GNU ld 2.44. The original native argument suite passed 343 tests. After adding the IFC spelling regression, all 344 passed. Changing the GNU disable handler to store an unspecified request failed the 144-case native check. Six incremental PE tests and eleven PE option tests passed under the auto-import filter. Wine was unavailable for the optional execution of a produced PE image.

On x86-64, `PeArgs` stayed at 1,368 bytes and the resolved `Args` at 5,320 bytes, both with eight-byte alignment. Optimized builds with and without the fix used the same source path and compiler, with default features and release LTO disabled. Across 12 fixtures, output images were byte-identical. Three alternating Callgrind pairs per fixture gave −0.0016% instructions for ordinary COFF, +0.0014% for explicitly disabled imports, +0.0033% for explicitly enabled imports, and +0.0024% for the MinGW COFF default.

The first 256-object response-file comparison gave +0.3631% median instructions. Twelve more pairs gave +0.2143% comparing medians and +0.0670% comparing means. Baseline runs ranged from 2,247,320 to 2,259,693 instructions and fixed runs from 2,246,836 to 2,260,316. A three-pair 64-object probe gave +0.7591%. Two runs of the same symbolized fixed binary differed by 11,140 instructions, mostly in Rayon idle waiting, work search and deque stealing. Six single-threaded pairs on the 256-object input gave +0.0256%. These measurements leave large-link wall time open.

```sh
cargo kani --tests -Z stubbing -p bald-args-pe-mingw --harness coff_auto_import_keeps_the_last_explicit_request_in_either_mingw_order
cargo test --locked -p bald-args-parse-pe --test auto_import
python3 scripts/verify-pe-auto-import.py --linker target/release/bald --gnu-ld ld.bfd
```

## IFC map reads and PDB output

An x86-64 COFF link places an input and an invalid UTF-8 IFC map between opposite IFC record switches. Across both orders, with and without PDB output, the link reads the map and reports the UTF-8 error only when IFC records and a PDB are both requested. The other three cases produce an executable, with a PDB exactly when requested. A companion test reads actual PDB type records on an enabled link and checks that a changed IFC digest invalidates a cached link.

```sh
cargo test --locked --no-default-features -p bald --test pe_rad -- ifc_
```

## Compatibility options on native COFF images

The CLR compatibility handler accepts joined values for `/clrthreadattribute`, `/clrimagetype` and `/clrsupportlasterror`. A colon with an empty value counts as joined. `/clrunmanagedcodecheck` also accepts the bare spelling. The Windows metadata switch accepts `/winmd:no` in any ASCII letter case. These are six extension forms across five keys. Cargo tests compare their reviewed forms with the production handler.

The native image survey links the same x86-64 object with each of six accepted and six rejected spellings, on either side of the input. It runs both named COFF and automatic dispatch with warnings promoted to errors. All 50 invocations met the oracle, including one baseline per driver. Each accepted option produced exactly the baseline executable bytes and no side file. Each rejected slash option named the unknown key and left no output. For comparison, pinned LLD 23.1.5 linked the baseline and diagnosed `/CLRTHREADATTRIBUTE:STA`, `/clrunmanagedcodecheck`, `/winmd:no` and `/winmd:yes` as missing files. These extensions implement Microsoft compatibility on native images.

Three Kani harnesses exercise the production fallback handler on canonical lowercase keys. One checks every valid UTF-8 value up to four bytes, plus absence, for Windows metadata. Two others cover 24 distinct keys, each with an absent value, an empty joined value and a representative nonempty joined value. They check bare-only, joined-only and dual-form rules separately. All six cover goals were reached. Changing the handler in a disposable build to accept every joined Windows metadata value failed the Kani acceptance assertion and the inventory-form test. The three solver runs took 17, 14 and 27 seconds respectively on the Cloud host.

The twenty pinned compatibility keys account for 22 accepted forms. A separate link survey puts each form before and after the object using Bald's named COFF driver, automatic selection and pinned LLD. A successful command must leave exactly one output file, byte-identical to that driver's own baseline. This covers a native x86-64 executable without debug data or exports. These 135 invocations include 45 pinned LLD invocations. The complete survey passed 625 producer cases and 260 consumer links. Other values, input kinds and effects of other options in the same inventory families remain open.

```sh
cargo test --locked -p bald-args-pe-compat --test compatibility_forms
python3 scripts/kani.py bald-args-pe-compat
python3 scripts/verify-pe-output-names.py --linker target/release/bald
```

## Ignored Mach-O options still own their operands

Twelve of the sampled ld64 spellings own one word, including `-dtrace`, `-stack_addr`, `-A` and `-Y`. Six own two, including `-segaddr`, `-section_order` and `-sectobjectsymbols`. The production classifiers give up `-A` and `-Y` outside ld64 syntax so the surrounding GNU parser can interpret them. The ordinary parser inventory test also compares each claimed spelling's arity against the pinned grammar.

Kani reached both dialects and verified the 18 spellings in 226 seconds. Changing the real `-sectobjectsymbols` classifier from two operands to one failed its named operand-count assertion. A first harness chose the option name through a symbolic array index. CBMC retained 18,982 verification conditions after simplification and exhausted the run's 4.75 million KiB virtual-memory allowance. Calling the same production classifiers at literal spellings while keeping the dialect symbolic left 26 conditions and completed. Both harnesses used a loop bound of 34.

The arm64 dylib survey exercises both Bald dispatch paths and pinned ld64.lld 23.1.5. Filling every owned slot with `-fatal_warnings` must still produce that driver's baseline dylib and a diagnostic naming the original option, whether the input comes before or after it. Truncating at each operand position must instead name the option and report a missing argument. One additional `-fatal_warnings` after the owned slots must promote the same warning text to an error and prevent output. The three drivers passed 237 invocations, including their baselines.

```sh
cargo test --locked -p bald-args-macho --test compatibility_operands
cargo kani --tests -p bald-args-macho --harness ignored_macho_options_report_their_operand_span_in_each_syntax
python3 scripts/verify-cli-auto-handoff.py --native-operands-only --linker target/release/bald
```

## Wasm diagnostic color through the terminal

The named Wasm survey compares Bald against the pinned wasm-ld on 749 command lines with each linker. The first 243 histories vary two option or operand positions and the help, version or link phase. On Unix with LLVM 23, 506 more vary 23 TERM settings, pipe versus pseudo-terminal and eleven invocations. They check exit status, image presence, invalid mode text, undefined-symbol diagnostics and the presence of ANSI escapes. The survey accepts either the standalone linker or universal Bald and invokes the Wasm personality explicitly.

Two existing production proofs were rerun against these observations. For every valid UTF-8 operand through six bytes, the first checks whether the mode is accepted and whether it enables color, with symbolic terminal and capability results. The second checks LLVM's terminal-name byte language for every byte sequence through sixteen bytes, including invalid UTF-8. Kani passed 1,132 and 662 checks respectively and reached all seven covers. The terminal system calls are modeled in the mode proof. The link survey uses real pipes and pseudo-terminals.

```sh
python3 scripts/verify-wasm-diagnostic-color.py --linker target/debug/bald
cargo kani --tests -Z stubbing -p bald-args-diagnostics --harness wasm_color_operand_spelling_and_terminal
cargo kani --tests -Z stubbing -p bald-args-diagnostics --harness unix_terminal_name_language
```

## ThinLTO index mode and the linked-module list

Wasm, COFF and Mach-O pass one index mode to the LLVM adapter. It represents an ordinary link, index-only with no list, or index-only with a nonempty list path. A bare index-only switch enables indexing and retains the last joined filename. A joined empty operand clears the filename while keeping indexing enabled. On Wasm and Mach-O, a nonempty third prefix field requires a module-list filename. A trailing separator alone is valid without a list. The COFF LTO option handler takes only the link's LTO tuning state.

On parent `42982f356f`, all three Bald personalities could discard the list after a bare switch. Wasm also accepted an explicitly empty filename with a three-field prefix replacement. Running pinned LLVM 23.1.5 exposed the differences. Replaying the COFF option-handler property on the actual parent independently failed the filename assertion after the second switch. The two-linker comparison and the Kani counterexample exercise different boundaries.

The shared Kani proof checks the update from each possible prior mode with any two Unix paths through four bytes, comparing filename bytes directly. An explicit empty operand and a bare switch are separate symbolic inputs. The invariant is inductive for histories of such operands. A mutation that ignored an empty operand on a previously enabled mode failed the list assertion. A separate 64-combination COFF proof checks the adapter's mode, module list, imports flag, native-object path and independent duplicate-definition flag, including absent tuning. It uses fixed names for the two output paths. Raw argv decoding and LLVM's C++ index writer are exercised by the link survey.

For an ordinary ELF process, Kani checks that a request naming a list followed by either a bare enable or an explicitly empty list is delegated to LLVMgold. The producer must remove its own emit-index control between the two switches and preserve both user operands in order. Both covers were reachable and all 2,848 checks passed. The isolated-process query is fixed to false. Actual ELF index generation runs in the artifact survey.

MinGW previously emitted an executable when asked to stop after indexing. Its ld.lld frontend now applies a linker option's typed COFF settings before appending the lowered strings to the GNU plugin arguments. This preserves the distinction from a raw plugin option, which pinned MinGW accepts and ignores. It also preserves the complete old, new and native directory fields when LLVMgold's spelling splits them across two records. ELF uses its own LLVMgold handoff.

Mach-O used to reject a valid three-field replacement even when a list was named. The shared native option decoder now consumes LLVMgold's two records as one linker option for both Mach-O and MinGW. It borrows the original strings and preserves the bare or joined form of the following switch. Pinned Wasm and Mach-O accept an empty native directory without a list. Both use the final prefix replacement, so a later two-field rule releases an earlier list requirement. Bald's Wasm check previously counted delimiters and rejected a valid empty directory.

The native decoding proof feeds two consecutive replacements through the production iterator. One replacement has a separate host record, and Kani chooses whether it belongs to the first or second. It checks the exact decoded operands, option names and end of input. All 246 checks passed and both orders were reachable. In this proof the generic key/value split panics if reached, so a prefix or companion mistakenly delegated to it fails verification. The actual link survey uses the complete parser.

The MinGW ownership proof checks the bare raw plugin operand, the explicitly empty form and every character-boundary prefix of the two filenames `Dir/é.list` and `=Other`. Each is consumed. A dash-prefixed LLVM backend option is delegated. Formatting an error or testing a GCC wrapper path panics in this harness, so those branches must be unreachable. All 904 checks passed and all three covers were reached. The real MinGW links separately cover one or two leading dashes and inspect the files left by the winning linker switch.

The native-directory predicate is byte-oriented because both separators are ASCII. Kani checks every byte string through six bytes against an independent scan, including empty fields and bytes outside UTF-8. All 243 checks passed, with both covers reached, in 15.8 seconds on this host. The earlier formulation involving UTF-8 validation and string splitting exhausted a 4.35 GB verifier process limit while reducing the formula. Reinstating the field-count rule failed the predicate assertion for the valid operand `;;`.

The survey uses ten index histories with imports enabled or omitted. Wasm and Mach-O take six prefix histories, including both override orders and an explicitly empty native field. COFF and MinGW vary prefix and object-suffix remapping. MinGW also appends an optional raw plugin operand in bare, explicitly empty or named form. The 380 histories divide into 120 Wasm, 120 Mach-O, 40 COFF, 20 ELF and 80 MinGW. All 1,140 links passed on pinned LLD, named Bald and universal Bald. A Wasm native object accompanies the bitcode for automatic selection because the universal linker treats raw bitcode as format-neutral. COFF uses a Windows x86-64 module and Mach-O an arm64 module. Each history checks status and diagnostics, the LLVM summary block, imports file, selected list bytes, preservation of any superseded list, and publication or preservation of the image.

Pinned ld64.lld can publish a summary and imports while reporting that the native directory requires a list. Bald validates the final options before starting LLVM. The survey checks the failure and the expected files for each driver, including preservation of an existing image and list. Both produce the requested files on success.

On this x86-64 host the sizes of `ThinLto`, LLVM adapter `Options` and Wasm `Options` stayed at 104, 256 and 1,440 bytes. Three alternating, CPU-pinned Callgrind pairs used the standalone Wasm release linker with ThinLTO enabled, one thread and incremental linking disabled. Both binaries ran from the same path. The one-object, 32-object and one-bitcode-index workloads produced byte-identical artifacts. Median guest instructions changed by +0.6502%, +0.3187% and +0.0102%. On a separate one-object symbol profile, 4,301 of the 4,420 additional instructions were under Rust startup's `pthread_getattr_np`. The inclusive cost of `bald_wasm::main` increased by 81 instructions. Three additional one-object pairs with the universal debug linker and process forking disabled changed median instructions by −0.0002% for COFF and +0.0481% for Mach-O. Mach-O counts varied by about 5% between individual runs. These measurements cover this Cloud host and these fixtures. Bare-metal elapsed time remains open.

```sh
python3 scripts/kani.py bald-llvm-lto-types bald-args-pe-compat bald-pe-lto-support bald-lto-index bald-lto-control
cargo build --locked -p bald --bin bald
python3 scripts/verify-thin-index-selection.py --linker target/debug/bald
```

## Fixed Mach-O operand groups

The build script derives each fixed arity from the same pinned Mach-O grammar row as the ownership scanner. Six semantic handlers destructure the resulting borrowed array or store it in a fixed-size backend record. This puts a drift check at the consumer. Changing the kind of `-rename_section` from four operands to three in an isolated build produced Rust error E0308 at the real section-rename collection. The reader allocates no strings. In particular `-sectorder` can discard its first two words and read the file using the borrowed third word.

Kani runs the production group reader twice on a bounded iterator. The first group has width two, three or four, the second has width four, and zero through nine words are available. It checks success, truncation, cursor position and the identity of every returned word, including empty and switch-looking operands. The harness models the public iterator operation with an eight-bit position. The executable survey exercises the real argument iterator and checks missing operands at every position of all six handlers. Options such as `-platform_version` still validate fields as they consume them, so diagnostic priority for these options needs a separate contract.

On a real arm64 link, the previous Bald accepted `-rename_segment 'X!Y' __OTHER` and published an image. Pinned ld64.lld rejected the name. Bald now checks every rename before entering the layout or incremental replay path. The byte proof compares all 256 byte values against the pinned set. An exhaustive Rust test enumerates all 64 validity combinations of one four-name section mapping and one two-name segment mapping and checks the full ordered diagnostic stream. A mutation that exchanged the treatment of dollar and hyphen failed the byte proof. The backend applies the configured error limit, including its truncation notice, to the ordered stream.

The link survey covers every non-NUL ASCII byte, three other Unicode scalars, all six name positions, repeated renames, help, truncation and both named and inferred Mach-O entry points. It reads the alias symbol, empty-section name, alignment exponent and bytes in the winning section. Bald implements the obsolete `-sectorder` file and pinned LLD ignores it. Both honor `-order_file`. The survey checks each behavior explicitly.

```sh
cargo test -p bald-macho-driver-ld64 --lib renames
python3 scripts/verify-macho-compound-operands.py --linker target/debug/bald
python3 scripts/verify-repro-operand-ownership.py --linker target/debug/bald
```

Three interleaved Callgrind pairs on this Cloud host compared the standalone release Mach-O linker with commit `07af459e69`. Both binaries used the same path, one CPU and one linker thread, with cache, incremental linking and forking disabled. The one-object control used 0.23% fewer median guest instructions. A link with 48 `-sectorder` requests used 1.48% fewer. A link with 48 four-name `-rename_section` requests used 2.04% more. All images matched byte for byte within each workload. These are instruction counts with Rust cross-crate LTO disabled. Bare-metal elapsed time remains unmeasured.

## PE file and section alignment at the writer

The alignment survey exercises PE32 and PE32+ with named and universal Bald, pinned LLD for COFF and MinGW, and GNU BFD for GNU PE. It reads the two independent optional-header fields after repeated switches in either order, across the inventoried spellings. The 252 comparisons include file alignment greater than section alignment, equal alignments and sub-page section alignment.

An open CLI precedence bug occurs before the writer. With an x86-64 entry object, pinned MinGW LLD accepts `--file-alignment=3 --file-alignment=512` and writes file alignment 512. Bald rejects the earlier 3. Pinned lld-link also accepts `/filealign:bad /filealign:512`, while Bald reports the superseded malformed number. Resolving the winning operand before validation needs a separate parser change. GNU BFD also accepts some winning non-power-of-two inputs which Bald rejects. The writer's independent power-of-two rule describes Bald.
