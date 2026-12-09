# CLI effects at the backend boundary

The [argument ownership checks](cli-argument-ownership.md) establish which words belong to each option. The checks below follow those choices through automatic driver selection and into the four output formats.

| Boundary | Evidence |
| --- | --- |
| Automatic driver | The detector proof selects the first eligible loose object among two objects and one archive. A separate proof checks positional binary scopes during fallback. The link survey checks required archive extraction, raw payload bytes and which backend diagnoses an invalid option. |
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

## PE base relocations and image protection

The GNU PE emulation inventory covers 71 names and the number of following operands they own. The LLVM MinGW inventory groups 311 spellings into 86 families, including four spellings of two Bald-specific aliases. The COFF effect inventory assigns all 900 rows of the pinned lld-link table to 117 families. Its drift test reconstructs exact spellings and operand forms, including literal colon values, joined arguments, the four slash-option prefixes and the double-dash options. It separately checks the names of Bald's extra slash handlers. An inventory entry records where a spelling belongs. Semantic evidence for this group follows below.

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
| LLVM COFF | 900 spellings | 117 | Slash and dash variants, colon values, and separate Bald extensions |
| LLVM MinGW | 311 spellings | 86 | Exact names, including Bald aliases, and operand forms |
| Wasm | 218 named spellings | 89 | One primary effect for each spelling in the independent token-role inventory |

The GNU PE emulation inventory separately covers 71 names. The shared native scanner also checks 404 extra words and spelling prefixes from parser sources against their reviewed per-personality operand counts. A source prefix can stand for many concrete words. The table counts grammar spellings and does not measure the fraction of backend behavior proved.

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

For ELF and Mach-O, `--check` walks the pinned TableGen alias edges and alternate prefixes against the reviewed families above. It identified seven spellings in the existing inventory whose families disagreed with their alias targets. The ELF plugin spellings for ThinLTO jobs, saved temporaries and time traces now share their targets’ families. Mach-O `-multi_module` shares interposition with `-interposable`. The Rust tests continue to check every spelling and operand count. In scratch copies, redirecting the upstream `--output=` alias to `entry` failed the generator check, and changing Mach-O `-alias` from two operands to four failed the Rust test. These checks establish alias-family agreement and operand ownership. Each family's behavior still needs its own evidence.

Ordinary Cargo tests also check the reviewed family of every spelling in the 205 ELF and 22 Mach-O groups with multiple spellings. The test fixtures come from the pinned TableGen records. Running the generator with `--check` verifies the fixtures themselves. Moving only Mach-O `-multi_module` back to the legacy module family failed the ordinary Cargo test without reading LLVM sources.

```sh
cargo test --locked -p bald-driver-options --test llvm_aliases
```

## Automatic backend selection

Eighty links exercise ELF, PE/COFF, Mach-O and Wasm through the universal binary. Each uses an extensionless object or one bearing another format's suffix. Five output names look like selectors or a terminator. The object appears on either side of the output option. The survey verifies that the requested literal output exists and reads its file header to check the resulting format and architecture where encoded. A Mach-O object alone must reach the Darwin deployment-target diagnostic. Successful Mach-O links supply the required platform and use static output. Twelve further links check an empty archive on either side of a loose object and a single-member archive as the sole input. The archive-only Mach-O case specifies arm64. With an arm64-only archive and no architecture option, Bald on this x86-64 host reported a missing entry. The explicit architecture selected the member. This survey leaves architecture inference from archives open.

The mixed-format survey pairs each of the four loose object formats with an archive from each format. The single archive member defines an unreferenced symbol. Both input orders run with zero or sixteen preceding empty archives, placing the real object on either side of the native detector's sixteen-input serial prefix. Across 64 combinations Bald's automatic driver emits the loose object's format and each pinned format-specific reference emits the same format. The check reads each image header.

A second matrix follows a required archive member through extraction. A loose entry function calls `payload`. A regular or thin archive contains its definition. An unrelated archive from each of the four formats appears before or after the loose object, with zero or sixteen empty archives first. The compatible member produces a final image of the loose object's format. Replacing it with a member that also defines `clash` causes a duplicate-definition diagnostic naming that symbol and leaves no output. These two outcomes distinguish extraction from silently ignoring the archive. All 512 links passed across the automatic driver and the four pinned format-specific references, including 256 expected rejections. The required archive follows its caller and matches its format in every case.

Kani checks three direct inputs in the serial detector. A regular or thin archive occupies any of the three positions. The two loose objects independently have ELF, Mach-O, COFF or Wasm headers, and the first can be marked binary. The first eligible loose object must determine the backend even when the other has a different format. Only an ELF winner returns x86-64 ELF architecture metadata. The proof checks the exact header-read count and fails if archive-member inspection or parallel I/O occurs. It calls the production header classifier. The fixtures provide short header bytes for extensionless paths, empty module-definition settings and no remaps. The unwind bound is twelve. Kani passed 1,239 checks and reached all three coverage probes. Allowing direct binary inputs to vote on the target failed both the selected-format and the read-count assertions.

Another 64 links pass four real object formats as raw data inside an ELF relocatable link. The scoped file can precede or follow the actual ELF object. The survey varies separate and joined switches and pads the command with zero or sixteen empty archives. It extracts the output data section to check every byte, verifies the binary size symbol, and finds the loose object's function in the text section. Both the automatic driver and pinned ld.lld passed.

The error path exposed a separate dispatch bug. With a raw Wasm object followed by a real ELF object, `-b binary blob -b default elf.o --error-limit=invalid` reported an unsupported Wasm option. The initial native parse had failed on the invalid number. Its Wasm fallback inspected the raw payload a second time and let that payload select the error handler. Moving the ELF object first produced the expected number diagnostic. A reference comparison found the discrepancy on all four ELF cases with the raw file first. Production commit `6a024a972f` excludes binary scopes when the fallback gathers format evidence. Native format options still fail when a genuine Wasm input selects the Wasm driver.

A separate Kani harness checks the scope used by that fallback. It starts with a retained input and applies three symbolic format-option transitions, each followed by a distinct candidate input. It checks operand consumption, the number of retained inputs and the identity at any output index for separate, joined, repeated, missing and unrelated options. It includes a sentinel word after each supplied operand. The bound is four input identities and unwind eighteen. Kani reported zero failures in 581 checks and reached all three coverage probes. Removing the truncation at a format switch failed the retained-length assertion. The executable error-path matrix covers both input orders, two spellings, two invalid options, and ELF versus genuine Wasm inputs. It checks the first diagnostic and preservation of a previous output on all 32 invocations. All passed after the fix. Two additional Unix probes repeated the failing ELF case with a raw filename containing byte FF and both reported the invalid error limit.

Three alternating CPU-pinned Callgrind pairs compared whole debug links against parent `6119705fcd`, with one worker, forking and incremental linking disabled. Median guest instructions changed by +0.0008% for named Wasm, +0.0050% for automatic Wasm, +0.0017% for automatic ELF and +0.0009% for automatic ELF embedding a raw Wasm object. All four outputs were byte-identical across builds. Bare-metal elapsed time remains unmeasured.

Twenty archive-only cases use an archive that defines the entry and zero, one or sixteen empty archives. With at least one empty archive first, automatic COFF and Wasm links fell back to ELF. Reversing the order succeeded. All twenty pinned format-specific links succeeded. This counterexample came from executable comparisons. The production fix advances past inconclusive archives while retaining the original path-remap positions. [PR #31](https://github.com/kevinheavey/bald/pull/31)

A Kani harness subsequently checks the production detector over every ordered pair of empty, bitcode-only, COFF and Wasm archives. The first concrete archive must determine the format. If neither is concrete, the first bitcode archive must supply the path for the ambiguity diagnostic. If both are empty, the detector must identify the first unknown path. Distinct names for both positions also check the input index passed to each header and member lookup. The harness compiles the production detection module directly and models filesystem headers, member classification and the absence of definition files for its eight one-letter names. Both inputs are direct file operands. Loose-object classification and parallel reads fail the harness. The unwind bound is ten. On the original implementation the outcome assertion failed. On the correction Kani reported zero failures in 1,075 checks and reached all three coverage probes. A disposable mutation that replaced the first bitcode path with the second failed the diagnostic-path assertion. With both production fixes the expanded Unix survey passed 212 successful Bald links, nine expected rejections and 92 pinned reference links.

Raw LLVM bitcode for each target must report an ambiguous-format diagnostic when given only a generic entry and output. Inserting a late `-flavor` must produce the ordering diagnostic first. A leading explicit flavor must successfully link each of the four bitcode files. On Unix, 24 further successful links use a non-UTF-8 input name, output name or both, with the input before or after the output option in each format. Each reads the image at the exact requested path and checks an adjacent output whose last byte differs. Those cases produced 120 successful links on Unix and nine expected rejections, including absence of output after each error. The survey also compares identical inputs named `input` and `i` followed by byte FF, with `-o -rpath` in both command lines. The four UTF-8 controls pass. On the verification base the four non-UTF-8 invocations all fail. The native argument transport combines the output operand with the next input as if it were a runtime search path. The survey retains the expected successful links and reports the four mismatches together. The universal Mach-O archives above use explicit architectures. General inference from mixed-architecture archives and other native-byte argument roles remain open.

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
cargo kani --tests -Z stubbing -p bald-response --harness native_response_
cargo kani --tests -Z stubbing -p bald-native-argv --harness native_response_
cargo kani --tests -p bald-input-file-name --harness every_encoded_non_utf8_single_byte_path_decodes_to_its_original_byte
RUSTFLAGS=--force-warn=semicolon-in-expressions-from-non-local-macros cargo kani --tests -Z stubbing -p bald-macho-driver-ld64 --harness rpath_deduplication_preserves_first_occurrences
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
RUSTFLAGS=--force-warn=semicolon-in-expressions-from-non-local-macros cargo kani --tests -Z stubbing -p bald-args-parse-a --harness force_load_consumes_one_path_and_preserves_neighboring_archive_modes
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
