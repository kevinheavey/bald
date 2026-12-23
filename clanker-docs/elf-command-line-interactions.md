# ELF command-line interaction verification

For operand ownership and library search across GNU ELF and WebAssembly, see
[CLI argument consumption and input selection](cli-input-selection.md).

## Mixed ELF options from a library request to an output file

For an entry object that calls `choice`, both `libchoice.a` and `libchoice.so`
can supply it. Each provider has its own ordinary strong undefined reference.
The same `--unresolved-symbols=ignore-in-object-files` can therefore allow
the archive link and reject the DSO link. A later `-r` can change which
provider is selected even after the operand has been read. GNU and LLD also
disagree on whether forced output survives a fatal warning.

Four Kani harnesses check this decision as one contract for both drivers.
The base case uses the parser defaults after the entry object. One induction step per driver selects an arbitrary state of its production
ELF output type and one more option or operand. Kani checks the mode
invariants on those states without a validity assumption.
It compares the production state to an independent model after each accepted
step. That includes the search setting at each library operand, the saved
settings restored by successive pops, and both sources' unresolved policies.
The final harness checks mode conflicts, each operand's effective search
after finalization, which providers' undefined references require reporting,
and whether their combined diagnostics block an otherwise successful output.
Kani must reach a pop that preserves four operands and a mix of archive and
DSO providers that produces two warnings. It must also reach a partial link
overriding an earlier dynamic search, GNU shared-mode history, and LLD
promoting a forced-output warning.

| Modeled events | Canonical switches |
| --- | --- |
| Output and library search | `-r`, `-shared`, `-pie`, `-no-pie`, `-static`, `-Bstatic`, `-Bdynamic` |
| Object and DSO reporting | Four `--unresolved-symbols=MODE` values, `-z defs`, `-z undefs`, `--allow-shlib-undefined`, `--no-allow-shlib-undefined` |
| Diagnostic and output policy | `--warn-unresolved-symbols`, `--error-unresolved-symbols`, `--noinhibit-exec`, `--fatal-warnings`, `--no-fatal-warnings`, `-w` |
| Position and scope | `--push-state`, `--pop-state`, a required `-l` operand |

The induction covers arbitrary finite interleavings of these 23 switch effects
after the entry object, with up to four library operands and up to four
simultaneously open scopes. The number of times scopes can open and close is
unbounded. The proof checks an empty-stack pop and both drivers' mode
conflicts. Each library has compatible archive and DSO providers, its archive
member is required, and its selected provider contributes one distinct,
ordinary, default-visible undefined reference. The output filename is fresh
and there are no unrelated diagnostics or link failures. The proof starts
at the semantic handlers for normalized options and ends at the output
policy. The order of diagnostic messages, filesystem lookup and emitted
bytes are outside that proof. The native checks exercise those links from
argv through execution.

Run the full check on x86-64 Linux with Kani 0.68.0, GNU binutils, LLD and
the glibc interpreter at `/lib64/ld-linux-x86-64.so.2`:

```sh
python3 scripts/verify-elf-cli-contract.py
```

The checker runs the four contract harnesses and the search-path proof
below. Its 5,760 single-library link invocations cross five mode histories, both
search settings, all nine object/DSO policy pairs, and all 16 combinations
of warning severity, promotion, suppression and forced output on each of four
drivers. It checks ELF type, the PIE flag, the provider's symbol and dynamic
dependencies, as well as diagnostic and exit status. It executes published
executables and PIEs, calls into published shared objects, and checks retained
relocations in partial objects. Representative partial objects are linked a
second time and executed.

Another 2,048 invocations cover all 16 ways of selecting archive or DSO
providers for four functions across four nested scopes. They cross executable
and partial output with four explicit unresolved policies and four diagnostic
settings on each driver. Each published executable returns a four-bit mask
identifying exactly which functions came from archives. Each partial object
must retain relocations against all four archives' missing symbols. The
checker compares named diagnostics and inspects the symbol table. With 32
mode-conflict and scope-underflow checks and ten script-selection checks,
the runner makes 7,850 primary linker invocations. Pass `--linker PATH` to
run only the native checks on an existing Bald binary.

### A filename that looked like a search option

With `ld.lld -T select.ld entry.o -o -Lghost -Lreal`, the word `-Lghost`
names the output file. Bald also used it as a directory when looking ahead
for linker scripts. With different copies of `select.ld` in `ghost` and
`real`, both commands succeeded. Bald's executable returned 47 from the
script in `ghost`. LLVM LLD's returned 19 from the script in `real`. With no
real search path, LLD diagnosed a missing script and Bald wrote an executable.

At `23cc9920d2` the failing proof gives Kani the choice of `-L` or `-o` as
the owner of the following `-Lghost` word. It selects `-o` and fails the
search-directory assertion. Replay it at that commit with:

```sh
cargo kani --tests -p bald-args-spelling --harness lld_search_path_operand_role -Z concrete-playback --concrete-playback print
```

The fixed lookahead uses the driver's existing option-arity scanner. A Kani
harness checks the two token roles in the production scanner. A separate
exhaustive Rust test puts a directory-looking operand and a genuine following
directory after each spelling in the pinned 657-row ELF option schema,
including both forms of joined-or-separate options. This also checks that
the order of actual directories is preserved. Run it with
`cargo test -p bald-driver-options --test library_path_roles`.
[LLD search-path collection](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/lld/ELF/Driver.cpp#L1550)

## ELF output mode and library search

A final relocatable link takes an archive for every `-l` operand, even one
before `-r`. An executable link can also take an archive because of a setting
at the operand's position. The difference becomes visible when the command
line cancels a partial link.

| Command line | GNU ld | LLVM LLD |
| --- | --- | --- |
| `-r -no-pie -lchoice` | Executable, archive supplies `choice` | Relocatable object, archive supplies `choice` |
| `-r -no-pie -Bdynamic -lchoice` | Executable, DSO supplies `choice` when dynamic output is permitted | Relocatable object, archive supplies `choice` |
| `-shared -pie -no-pie` | Executable with GNU's permissive shared-mode unresolved defaults | Shared object |
| `-r -pie -no-pie` | Error at `-pie` | Relocatable object |

GNU rejects a request for partial output while shared or PIE output is active,
and vice versa. LLD records partial and shared requests, lets the last PIE
switch set or clear the PIE request, and rejects conflicting requests at the
end. Push/pop saves the positional library-search setting. The output kind
and GNU's history of having seen `-shared` survive a pop.
[GNU ld option handling](https://github.com/RTEMS/sourceware-mirror-binutils-gdb/blob/binutils-2_44/ld/lexsup.c#L1242-L1381) · [GNU library search](https://github.com/RTEMS/sourceware-mirror-binutils-gdb/blob/binutils-2_44/ld/ldfile.c#L594-L598) · [LLD option handling](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/lld/ELF/Driver.cpp)

### A Kani counterexample

At `87859aa0be`, Kani selected GNU `-r -no-pie`. Bald correctly switched
back to executable output but searched for the next library dynamically.
With both providers on disk, GNU ld linked in the archive and its executable
returned 23. Bald recorded a dependency on `libchoice.so` and returned 37.
The fix switches subsequent operands to archive search at GNU `-r`; a
later `-Bdynamic` can still change that setting. To replay at that commit:

```sh
cargo kani --tests -p bald-args-parse-a --harness gnu_library_search_after_mode_sequence -Z concrete-playback --concrete-playback print
```

### Coverage and reproduction

The defaults and transition harnesses call the production handlers for
`-r`, `-shared`, `-pie`, `-no-pie`, `-static`, `-Bstatic` and `-Bdynamic`.
GNU stores a single current output kind. Every shared state carries the fact
that `-shared` occurred, and a later kind can retain that history. LLD stores
three pending requests so a later `-no-pie` can repair a conflict. Both
representations belong to the production parser.

The transition proof starts from every value of each driver's ELF mode type.
It compares the next state and finalization result with an independent switch
table. Together with the default case this covers any finite ordering of the
seven switches. A rejected GNU mode transition preserves the preceding mode
and library search. The proof also checks the GNU leading-static marker,
shared-mode history and the effective search for an earlier and a later
operand. A third harness captures operands inside and after a scope containing
`-r`, with or without a later `-no-pie` and `-Bdynamic`.

A fourth harness checks the effects of clearing PIE for gold, suppressing
dynamic output for GNU raw formats, and entering platform-specific mode
through a PE shared setting or a Mach-O output selection. It checks the
result of that transition from every ELF mode, including a Mach-O dylib with
PIE and no earlier ELF `-shared`. The input-scope harnesses below cover the
stack operations.

| CLI operation | Spellings exercised in complete links |
| --- | --- |
| Select output | `-r` and the long names `relocatable`, `shared`, `Bshareable`, `pie`, `pic-executable`, `no-pie` |
| GNU partial/shared aliases | `-i`, `-Ur`, `--Ur`, and `-G` without a numeric operand |
| Select search | Long names `static`, `Bstatic`, `dn`, `non_shared`, `Bdynamic`, `dy`, `call_shared`; GNU `-a archive`, `-a shared`, `-a default` and their joined forms |
| Save/restore search | Long names `push-state` and `pop-state` |
| Request a library | `-lchoice`, `-l choice`, `--library choice`, `--library=choice`; LLD also accepts the two single-dash long forms |
| Bald GNU extensions | `-nopie`, `--nopie`, `-no-pic-executable`, `--no-pic-executable` after `-pie` |

For entries described as long names, the checker exercises both one and two
leading dashes. The spelling checks cover selection of output kind or library
provider. They do not exercise target-specific meanings such as constructor
handling under GNU `-Ur`.

On x86-64 Linux with GNU binutils, LLD, the glibc interpreter and Kani
0.68.0, run:

```sh
python3 scripts/verify-elf-link-modes.py
python3 scripts/verify-elf-unresolved-options.py
python3 scripts/verify-elf-input-scopes.py
```

Each runner accepts `--linker PATH` for complete links only. The mode runner's
2,616 links cover every sequence of up to three canonical switches, operand
placement around `-r` and nested scopes, the spellings above, and the GNU
restriction on a selected DSO after a leading static request. It checks ELF
type, the PIE flag, the `choice` symbol and dynamic dependencies. It executes
the GNU counterexample. A header-covering script isolates GNU's retained
nonpaged layout in canceled partial links that need dynamic headers.
The proof starts after spelling resolution. File lookup, interpreter policy,
the emitted ELF and execution are checked with concrete inputs. Response
files, general linker scripts and other object formats are outside this family.

### PIE at a fixed load address

The same x86-64 PIE request has different loader-visible results under GNU ld and LLD. With two `PT_LOAD` segments starting at zero and 4096, both emit `ET_DYN`. With both loads moved up by `0x400000`, GNU ld emits `ET_EXEC` and pinned LLD still emits `ET_DYN`. A shared object remains `ET_DYN` at either base. Cancelling PIE yields `ET_EXEC` at either base. The link survey reads the addresses as well as the file type and exercises both orders of PIE selection. The named and explicitly selected Bald drivers use the same expectations as their respective references. Automatic selection uses the LLD expectations.

The production header-writer test also supplies zero-address non-load records and a zero-address load *after* a nonzero load. It covers nine ordered pairs of records, four output-mode and driver combinations, and four target encodings (x86, x86-64, big-endian Arm and s390x). Replacing the minimum load address with the first load address in a disposable build failed this test. The Kani output-mode proof covers the parser transition. These 144 writer cases and 56 fixed-address links check the emitted file type.

```sh
cargo test --locked -p bald-output-patch --test output_machine
python3 scripts/verify-elf-link-modes.py --bald target/debug/bald
```

An exploratory x86-64 interpreter probe exposed a separate compatibility question. With a single assembly object defining `_start` and carrying an empty non-executable stack note, both Bald personalities generated a `PT_INTERP` containing `X` for `-shared --dynamic-linker=X`. GNU ld 2.44 and pinned LLD 23.1.5 omitted that segment. An existing Bald test explicitly expects a shared library to get a named interpreter in its as-needed fixture. On the single-object fixture, GNU ld also emitted a one-NUL-byte interpreter for `-pie --dynamic-linker=`, whereas Bald omitted it. The loader-interpreter family remains open in the evidence index.

## Unresolved symbols

An unresolved reference can come from a regular object or from a shared
library used as input. Each source has its own policy. The last option
addressing that source wins. Until one is given, an executable normally
diagnoses the reference and a shared output permits it. In GNU mode an earlier
`-shared` can also change the default for a subsequent executable. This claim concerns ordinary strong,
default-visible references with the default diagnostic severity.

| Option | Object reference | Input shared library's reference |
| --- | --- | --- |
| `--unresolved-symbols=report-all` | Report | Report |
| `--unresolved-symbols=ignore-all` | Ignore | Ignore |
| `--unresolved-symbols=ignore-in-object-files` | Ignore | Report |
| `--unresolved-symbols=ignore-in-shared-libs` | Report | Ignore |
| `-z defs`, `--no-undefined` | Report | Preserve |
| `-z undefs` | Ignore | Preserve |
| `--allow-shlib-undefined` | Preserve | Ignore |
| `--no-allow-shlib-undefined` | Preserve | Report |

For example, `--unresolved-symbols=report-all -z undefs` still requires
an error for a missing symbol in an input shared library. Reversing the two
options also requires an error for a missing symbol in a regular object.

Run `python3 scripts/verify-elf-unresolved-options.py` on x86-64 Linux
with the repository Rust toolchain, Kani 0.68.0, GNU `as`, `ld.bfd` and
`ld.lld` on PATH. Use `--linker PATH` to run only the complete links.

Kani checks the production default, then chooses an arbitrary typed object
policy, shared-library preference and next option. Each transition must
preserve the other source's preference or update both as the table specifies.
It also checks the effective `-z defs` bit and the mode passed to symbol binding.
Every combination can be checked directly. The base case and symbolic step
cover any finite ordering or repetition of these options.

The complete-link checker reaches every pair of prior settings (default,
report or ignore on each axis). From each pair it exercises 13 command-line
spellings, including joined and separate `--unresolved-symbols` arguments,
plus the empty command-line policy. It links each sequence as an executable
and as a shared library, with the missing symbol in each of the two kinds of
input. It checks every outcome independently on Bald's GNU and LLD drivers,
GNU ld and LLVM LLD. A success must produce the requested ELF kind and retain
the input that references the missing symbol. An error must name the missing
symbol and leave no output. These are 472 scenarios and 1,888 linker runs.

The handoff proof calls the production ELF argument builder with an arbitrary unresolved-symbol policy, all four resolved output kinds and either driver. GNU can have left a previous shared mode. The proof checks object references and shared libraries' own undefined references independently using the predicates that the backend reads. A partial link defers both. An ordinary dynamic executable with object-only reporting after shared mode and a shared output with library-only reporting both reach their coverage probes. The mode survey compares actual links for both kinds of missing definition, before and after mode switches. Kani passed 35,097 checks at unwind 10 and reached all three coverage probes. Dropping the library-report bit from the argument builder in a disposable build failed the assertion on the backend shared-library predicate.

```sh
RUSTFLAGS=--force-warn=semicolon-in-expressions-from-non-local-macros cargo kani --tests -p bald-args-build-elf --harness output_mode_and_explicit_undefined_rules_reach_the_elf_backend
```

### GNU output-mode history

GNU ld keeps the permissive default from `-shared` when `-pie` or `-no-pie`
switches the output back to an executable. An explicit option for one source
of references overrides only that source. For example, with
`-shared -no-pie -z defs`, a missing symbol in a regular object is an error.
The same missing symbol in an input shared library is permitted. Bald formerly
rejected both. The policy-setter proof passed on that implementation because
the discrepancy arose when the parser finalized the settings.

Kani checks finalization after leaving shared mode for both executable and
PIE output. A second finalization proof checks both production diagnostic
predicates for all four output kinds, including relocatable links, which
defer these references. A cover exercises the case with an explicit object
reporting policy and an inherited shared-library policy.

The complete-link check exercises that boundary. It reaches all 45 combinations
of output-mode history and unresolved-symbol policy, then tries each of the
three mode flags and eight policy effects as the next option. Including the
empty sequence, this gives 496 command lines, each tested with the reference
in an object and in a DSO, on Bald in GNU mode and GNU ld. The checker reads
the ELF type and the PIE flag as well as the diagnostics. The 1,984 additional
links bring these two families to 3,872.

A fourth harness crosses both drivers' resolved output modes with every
reachable policy pair. It checks the production predicates for ordinary
object and DSO references. A further 720 links put each of the nine policy
pairs before and after five mode sequences on Bald and the references,
bringing the suite to 4,592. A partial link must retain the object's undefined
symbol with a relocation referring to it, even under an explicit reporting
policy. A directly named DSO must be rejected in partial output. The next
family takes the resulting reporting decision as its input.

### Required symbols, archive extraction and retained shared libraries

Both GNU ld and ELF LLD use `-u name` to request archive extraction. A name
mentioned only by `-u` may remain undefined. GNU also accepts
`--require-defined=name`. Every occurrence adds a separate obligation,
including repetitions of the same name. GNU checks these in reverse command
line order. LLD rejects this option at argument parsing.

For example, suppose `both.so` exports `a` and `b`, and `entry.o` needs
neither. Under `--as-needed` GNU drops the library. With
`--require-defined=a --require-defined=b`, GNU reports first `b`, then `a`.
Kani selected these two different missing names at commit `ecbca49080`.
Bald's dependency checker reported only `a`. Replay the failing assertion with

```sh
cargo kani --lib -p bald-dso-selection-policy --harness gnu_required_symbol_occurrences -Z concrete-playback --concrete-playback print
```

Native testing found a separate publication error. Adding `--noinhibit-exec`
made GNU report the missing names and write the output. Bald still returned a
failure and left no executable. The fixed checker keeps these diagnostics
independent of ordinary reference severity and warning promotion. GNU `-w`
silences them and permits output. An object relocation against a required
name still has its own ordinary unresolved-symbol policy.

The Kani harness checks zero to three occurrences over two names, including
duplicates, regular definitions, absent or weakly undefined names, and two
candidate DSOs with independent export and retention choices. It checks the
exact sequence of diagnostics and the decision to continue with or without
forced output. It starts with the requirement list and symbol/provider facts.
Real links check parsing, archive extraction, DSO retention, actual diagnostics
and publication. A different fatal error may stop the link before final DSO
selection. The proof makes no claim about the remaining diagnostics on that
path.

Native checks also exercise the ELF header anchor. GNU can emit an automatic
`__ehdr_start` in the finished image and still diagnose
`--require-defined=__ehdr_start` because it checked the requirement earlier.
An explicit script assignment or `--defsym` can satisfy it. The checker
examines the symbol in the forced output both with and without mapped headers.

On x86-64 Linux with Kani, GNU binutils, ELF LLD and glibc, run

```sh
python3 scripts/verify-elf-required-symbols.py
```

The 1,544 native checks compare executable, PIE, shared and partial outputs
across Bald's two ELF drivers and the two references. It inspects symbol tables and
dynamic dependencies, executes published executables and PIEs, and checks
that a partial link can preserve a relocation against a missing required
name. Use `--linker PATH` to run the native cases on an existing binary.

## Unresolved diagnostic severity and output retention

For an ordinary strong undefined reference selected for reporting, the last
of `--warn-unresolved-symbols` and `--error-unresolved-symbols` requests its
severity. The last of `--fatal-warnings` and `--no-fatal-warnings` controls
promotion. A separate setting remembers a request to retain output, including
the implicit request from GNU `-w`.
This produces observable differences between the two linkers.

| Flags on an executable with one reported unresolved reference | GNU ld | LLVM LLD |
| --- | --- | --- |
| `--warn-unresolved-symbols --noinhibit-exec` | Warning, output written | Warning, output written |
| `--noinhibit-exec --error-unresolved-symbols` | Error diagnostic, output written | Warning, output written |
| `--warn-unresolved-symbols --fatal-warnings` | Warning, link fails | Error, link fails |
| All of `--warn-unresolved-symbols`, `--fatal-warnings`, `--noinhibit-exec` | Warning, output written | Error, link fails |
| `-w` alone | Silent, output written | Error, link fails |

GNU keeps the diagnostic level and forced output independent. LLD makes a
recoverable error a warning under `--noinhibit-exec`; its `--fatal-warnings`
and `-w` then apply to that warning. An ignored ordinary reference produces no
diagnostic in either driver.

GNU `-w` silences only ld's own `einfo` messages, which is why the unresolved
error above disappears and the output survives. BFD prints some warnings
through its own handler, and `-w` leaves those on: the executable-stack
warnings, the RWX LOAD segment warning and "allocated section not in segment".
Bald sends them through `Diagnostics::bfd_warning`. `-w` also clears an earlier
`--fatal-warnings`, but a later one still fails the link on a BFD warning. Only
an explicit `--noinhibit-exec` keeps that output (GNU ld 2.44:
`-w --fatal-warnings -z execstack` exits 1, `--fatal-warnings -w` and
`-w --fatal-warnings --noinhibit-exec` exit 0).
[GNU ld option handling](https://github.com/RTEMS/sourceware-mirror-binutils-gdb/blob/binutils-2_44/ld/lexsup.c#L1135-L1180) · [LLD recoverable errors](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/lld/ELF/Driver.cpp#L83-L90) · [LLD warning controls](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/lld/ELF/Driver.cpp#L656-L661)

At `aa9b687a7b` Kani chose the first row from nine ordered pairs. The original
Bald executable printed an error on the same input for which GNU ld printed a
warning. Checking the second row also exposed an output difference: Bald in LLD
mode exited 1 and left no file, while LLVM LLD exited 0 and wrote the image.
To replay the original failing assertion at that commit:

```sh
cargo kani --tests -p bald-args-parse-a --harness gnu_unresolved_severity_pair -Z concrete-playback --concrete-playback print
```

The fixed default and transition harnesses use the production option handler,
ordinary-reference diagnostic classification, and fatal-warning publication
check. They start from every typed combination of requested severity and output
retention and check one option step against the independent model. Together
with the default, this covers every finite sequence of the six switches in both
drivers. The transition also checks the `--no-warnings` spelling and the GNU
`--noinhibit_exec` alias, including rejection by LLD. The reporting decision is
symbolic, so each state is checked with a reported and an ignored reference. Both
dialects' outcomes for an otherwise fatal warning under forced output have
explicit reachability checks. As a sensitivity check, mapping every forced
output to `ReportOnly` makes the transition proof fail for GNU warning mode.
The proof assumes one ordinary reference and no independent cause of link failure.

Run `python3 scripts/verify-elf-unresolved-severity.py` with the same x86-64
Linux toolchain. Pass `--linker PATH` for native checks only. The 1,484 links
exercise all six switches after every distinct prefix policy (12 GNU and
16 LLD), plus default and alias cases. Four invocations check that LLD and
Bald’s LLD driver reject the underscore alias even with forced output and
suppressed warnings. The missing reference comes from a regular object or
a DSO and is separately reported or ignored. The runner
checks the named diagnostic, exit status, presence of a newly written output
and ELF kind, then executes every accepted image. The object case reads the
zero left by the unresolved relocation. The DSO case supplies the missing
definition only at runtime. Diagnostic wording and output bytes are observed
here on real files. Pre-existing output, other diagnostic classes and I/O
failures have separate behavior outside this family.

## Positional library selection

Run `python3 scripts/verify-elf-input-scopes.py` on x86-64 Linux with the same
tools, GNU `ar`, and the x86-64 glibc interpreter at
`/lib64/ld-linux-x86-64.so.2`. Pass `--linker PATH` to check an existing Bald
executable. The default command runs three Kani harnesses against the real
`InputScope`, `InputState` and their Rust vector of saved frames.

| Setting at an operand | Observable effect |
| --- | --- |
| `-Bstatic` or `-Bdynamic` | When an archive and a DSO both supply the requested library, the archive or DSO supplies its function. |
| `--as-needed` or `--no-as-needed` | A DSO supplying a required symbol is retained. An otherwise unused DSO is retained only with `--no-as-needed`. |
| `--whole-archive` or `--no-whole-archive` | An otherwise unreferenced archive member is included only with `--whole-archive`. |
| GNU `--copy-dt-needed-entries` or its negation | An explicitly named DSO's dependency can satisfy a direct undefined reference when copying was enabled at the parent DSO. |

A push saves the four flags active at that position. A pop restores the most
recent saved settings. Operands that have already been recorded keep their
original settings. Input format, lazy-object mode and group membership survive
a pop with their current values.

The base harness checks the default operand, empty-stack underflow, and reuse
of an empty stack with arbitrary reserved capacity within the bound. The
nested harness chooses all four flags independently in each of three scopes,
records three operands, then pops twice. The stack-step harness starts with
symbolic capacity and depth up to 1,048,576 frames. It selects an arbitrary
older frame and checks that a push or pop preserves it. It checks the
restored flags, stack length and the new top on a push, including a push that
grows the allocation. Both deep pop and reallocation paths have reachability
checks at 1,024 frames. The runner rejects an incomplete solver result. This
bound applies to frame count. Allocation success and Kani's allocator model
are assumptions.

The link checker places five distinct sets of libraries before, inside and
after two nested scopes. It exhausts all 512 assignments of the three common
switches to the outer, middle and inner scopes, then makes 48 single-switch
changes to check that the other settings survive. Four additional cases cover
defaults, open frames at end of input and unmatched pops. These run on Bald
in GNU and LLD mode and both reference linkers. Each successful image must
have the expected archive definitions and ordered `DT_NEEDED` entries. Linux
executes it and its exit status identifies which of the five functions came
from archives. A referenced anchor DSO keeps the interpreter in use in every
case. The entry object precedes the search switches, so output mode stays fixed.

An additional 40 cases per GNU driver place a parent DSO in each scope and
require its transitive dependency directly from the program. They check
diagnostic, dependency entries and runtime result. Together the two families
give 2,336 complete links. Other spellings, response-file expansion, linker
scripts, and arbitrary archive graphs remain outside this complete-link family.

## LLD paired `-z` options

LLD's `getZFlag` reads its argument list in order. Each spelling updates one
boolean, so the last occurrence in a pair wins and the other settings retain
their values. The original proof used the following eight pairs and defaults from
[LLVM LLD 22.1.8](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/lld/ELF/Driver.cpp).

| Positive keyword | Negative keyword | Default |
| --- | --- | --- |
| `combreloc` | `nocombreloc` | On |
| `copyreloc` | `nocopyreloc` | On |
| `now` | `lazy` | Off |
| `relro` | `norelro` | On |
| `text` | `notext` | On |
| `sectionheader` | `nosectionheader` | On |
| `keep-text-section-prefix` | `nokeep-text-section-prefix` | Off |
| `pack-relative-relocs` | `nopack-relative-relocs` | Off |

The current base harness checks the stored defaults for eleven pairs. The additional pairs select dynamic undefined weak symbols, REL versus RELA relocations, and garbage collection of sections referenced by start/stop symbols. The weak-symbol and relocation requests start unspecified. Bald initially retains sections referenced by start/stop symbols in both personalities. Pinned LLD defaults to garbage collecting them. The transition proof checks explicit requests independently of that default difference.

The step starts from any combination of the eleven policies, including every unset/positive/negative state for text relocations, weak symbols and relocation encoding. Each of the 22 spellings must change exactly its own observed setting and preserve whether each unrelated request was explicit. Either RELRO spelling must also record an explicit RELRO request. Successive steps cover any finite history of the 22 keywords. The [paired-option inventory](cli-backend-contracts.md#elf-loader-flags-and-paired--z-requests) identifies which upstream switches the common keyword handler owns. The executable check below follows the COPY pair into an actual relocation.

**Counterexample before the fix.** Kani chose pair 1 (zero-based), positive
spelling, with the prior COPY setting disabled. It failed the state assertion.
A second counterexample failed the recognition assertion for the same keyword.
The failing proof is committed at `48c77af783` with the original production
code. This command prints the solver's inputs at that revision.

```sh
cargo kani --tests -p bald-args-values --harness lld_z_pair_transition -Z concrete-playback --concrete-playback print
```

A regular object reads a variable in a DSO using x86-64 RIP-relative
addressing. With `-z nocopyreloc -z copyreloc`, LLD emits a COPY relocation
in the executable. Bald used to warn about the second keyword, retain the
first setting, and reject the link. With the fix, Linux runs the executable
and reads the DSO's initial value through the copy.

Run `python3 scripts/verify-elf-z-pairs.py` on x86-64 Linux with the same
Kani toolchain, GNU `as` and `readelf`, GNU ld, LLD, and the glibc
interpreter at `/lib64/ld-linux-x86-64.so.2`. It runs both proofs and
checks every sequence of zero, one, or two COPY keywords on Bald and LLVM
LLD. It also checks that GNU ld and Bald's GNU mode diagnose the LLD-only
positive spelling. The reference LLD is selected by the repository’s toolchain. `--linker PATH` runs only the executable cases.

A further 192 links cross the REL/RELA, dynamic weak-symbol and start/stop GC pairs. Each driver sees all eight final policies in all six orders, both directly and after an opposite request for each policy. Live code references a linker set, one of its members, an undefined weak symbol and a pointer with an addend. The image checks cover the retained set bytes, the weak import and its GOT relocation, and the local pointer’s relocation location and addend. Pinned LLD writes both x86-64 encodings. Bald writes RELA and diagnoses an explicit final REL request as unsupported. All 48 such Bald invocations must produce that single diagnostic and leave no image. A superseding RELA request must succeed. A scratch wrapper that reversed the final start/stop collection switch failed the retained-byte assertion.

## LLD dynamic relocation packing

With `--pack-dyn-relocs=unknown --pack-dyn-relocs=none`, LLD links a shared
object using ordinary relocations. Bald used to stop at `unknown`. Kani chose
this pair from 49 ordered pairs before it was tried on either linker. Replay
the failing acceptance assertion at commit `ce033f041d` with:

```sh
cargo kani --lib -p bald-args-parse-b --harness lld_relocation_packing_acceptance -Z concrete-playback --concrete-playback print
```

Two independent choices determine what LLD emits. The last
`-z pack-relative-relocs` or `-z nopack-relative-relocs` selects whether the
glibc override is active (default off). When active, it selects RELR with the
glibc ABI dependency policy and suppresses Android packing. Otherwise only
the last `--pack-dyn-relocs` value matters (default `none`). An invalid value
in that position fails the link. Turning the override off can therefore
expose a previously masked error. See
[LLD 22.1.8 Driver.cpp](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/lld/ELF/Driver.cpp#L1914-L1921).

The Kani base and transition harnesses call Bald's production format setter,
`-z` keyword handler and packing resolver. They check the stored choice even
while masked, including which invalid value is reported, and all three output
settings (RELR, Android, glibc). The initial state and one step from every
mode and switch setting establish the result for any finite sequence over
the four supported modes, two representative invalid strings and both
switches. Argument tokenization and relocation encoding are outside the proof.

Run `python3 scripts/verify-elf-relocation-packing.py` on x86-64 Linux with
Kani, GNU as and LLVM LLD on PATH. It runs the proofs and links a shared object
with both a local pointer and a preemptible symbol reference. For each driver
it checks all 400 sequences of up to three choices (four modes, one invalid
value and both switches), exercising both long-option spellings and a missing
operand. It checks the dynamic tags and nonzero sizes for ordinary RELA,
Android RELA and RELR tables, or the diagnostic and absence of an output file.
Pass `--linker PATH` to run just the complete links.

## LLD duplicate-definition options

ELF LLD allows multiple definitions if `-z muldefs` occurs anywhere or the
last of `--allow-multiple-definition` and `--no-allow-multiple-definition`
allows them. The default rejects duplicate strong definitions.
[LLD 22.1.8 readConfigs](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/lld/ELF/Driver.cpp#L1357-L1360)

At `57945af61f`, the nine ordered pairs of these options were presented to
Kani. It chose `-z muldefs --no-allow-multiple-definition`. On a real link
Bald reported `duplicate symbol: selected`. LLD accepted the same objects
and ran the first definition. To reproduce the failing assertion at that commit:

```sh
cargo kani --tests -p bald-args-common --harness lld_multiple_definitions_pairs -Z concrete-playback --concrete-playback print
```

The default and transition proofs now check the production option state, its
effective permission, and whether a future long option can revoke that
permission. Induction covers any finite sequence of the three options.
The [ordinary binding proof](link-binding-mir.md) independently checks definition selection with
either permission and either linker personality. For direct, unversioned
strong and weak section definitions it checks the exact winning file and
symbol index and whether a duplicate needs reporting. The CLI-to-resolver
wiring and the emitted executable are exercised by complete links.

Run `python3 scripts/verify-elf-multiple-definitions.py` on x86-64 Linux with
Kani, GNU as, LLVM LLD and an executable temporary directory. It runs the two
option harnesses and 640 links: 40 option sequences of length zero through three,
four pairs of strong/weak providers, both input orders, on Bald and LLD.
Each accepted image must execute the correct provider. Rejections must name
both providers and leave the output path absent. Use `--linker PATH` for just
the complete links. The ELF GNU driver has its own option grammar; GNU ld
2.44 rejects the negative long spelling.

## ELF archive group and library brackets

LLVM ELF LLD uses one flag for group membership and another for lazy library
extraction. Either opener enters a group. Closing a group can leave extraction
lazy. For example, `--start-lib a.o --end-group b.o --end-lib c.o` makes both
`a.o` and `b.o` lazy. Only `a.o` belongs to the group, and `c.o` is eager.
At `c452e3a6b6`, Bald rejected the first `--end-group`. LLVM LLD 22 accepted
the same link. Given a symbolic choice between the two openers, Kani selected
`--start-lib` as the counterexample for the old group-close check. GNU ld
permits nested explicit groups and rejects a close outside a group.
[LLVM ELF Driver.cpp, createFiles](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/lld/ELF/Driver.cpp#L2173-L2208)

The input harnesses compare the group and laziness stamped on a file with an
independent four-state table. A separate transition proof starts with symbolic
group IDs, GNU nesting depths, LLD positions, earlier diagnostic kinds and
COFF overrides. It checks all four bracket operations in either frontend,
including the first-error rule and exhaustion of either 32-bit counter.
The ordinal and depth checks cover one step from any representable reachable
state, which extends the result to finite histories starting at the defaults.

Run `python3 scripts/verify-elf-input-brackets.py` on x86-64 Linux with Kani,
GNU as and LLVM LLD on PATH. It runs the three proofs and compares 341 command
lines of up to four bracket options with LLVM LLD, including the short group
spellings `-(` and `-)`. A distinct unreferenced object after each option
makes lazy extraction visible in the output symbol table. Rejected commands
must report the same first bracket error and leave no output. Pass `--linker PATH` to run just the 682 complete links.

## ELF section address options

GNU ld processes each `-Ttext`, `-Tdata`, `-Tbss` and `--section-start` in
command-line order. LLD validates every named `--section-start`, then applies
only the last short option for each of the three sections, in text/data/bss
order. Consequently, LLD accepts `-Ttext=broken -Ttext=400000`. GNU ld
diagnoses `broken`. Replacing the second option with `-Tdata=400000` or
`--section-start=.text=400000` leaves the error pending in LLD. Bald
previously rejected all three cases. The repeated-short mismatch surfaced in a reference-link comparison.
[LLVM ELF Driver.cpp, getSectionStartMap](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/lld/ELF/Driver.cpp)

The state harnesses call the production option handlers. The precedence
property covers both frontends, all four short/named pairings for each of the
three sections and every 64-bit operand. A named request for a fourth section
separates the pair. The harness reserves space for those two distinct names.
The assertions check both effective addresses, the unique entry per section
and the short addresses retained for linker scripts.
A second property supplies two bad short operands, then a named override
and an optional short repair. It checks the first surviving error for every
ordered pair of sections. Clearing all pending errors
on a repair made this assertion fail in Kani.

GNU ld also saturates hexadecimal magnitudes above 64 bits to `UINT64_MAX`,
including with a minus sign. An in-range negative magnitude wraps modulo
2^64. The numeric harness compares the production parser with those rules
and LLD's unsigned, range-checked grammar. It checks six boundary spellings
across both frontends, including a padded maximum, a negative maximum and
trailing junk after overflow. The old parser
fails the Kani assertion for `10000000000000000` in GNU mode.

Run `python3 scripts/verify-elf-section-starts.py` on x86-64 Linux with Kani,
GNU as, GNU ld and LLVM LLD on PATH. The executable links compare the emitted
addresses of `.text`, `.data`, `.bss` and `.extra`, or the first offending
operand and absence of output. Relocatable links exercise boundary addresses
without needing a loadable segment at the end of the address space. LLD
information requests also check whether help takes priority and whether a
version banner accompanies an address diagnostic. The runner compares 350
frontend/argument combinations (700 invocations). Pass `--linker PATH`
to run those comparisons alone.

## Build IDs and thread selection

A build-ID option replaces the entire previous selection, including its
diagnostic. This matters for Bald's `--no-build-id` extension. Previously,
`bald-elf --build-id=bad --no-build-id input.o` still failed. The Kani
harnesses apply each option class from each previous selection class, check
the selected hash size, explicit hex bytes, warning or error, and exercise
both outcomes of the UUID entropy request. Only that OS call is stubbed.

The thread proof compares six operand spellings across the three CLI grammars
and arbitrary worker limits. It checks the effective worker count, the
original operand attached to an invalid ThinLTO fallback and the effect of
explicit jobs. Full links exercise both option orders and verify that a later
worker selection replaces the fallback. These checks cover option resolution;
actual ThinLTO execution is outside their scope.

Run `python3 scripts/verify-elf-cli-selections.py` with Kani, GNU as, GNU ld
and LLVM LLD on PATH. It reads the build-ID note in linked ELF files and
compares exit status and diagnostics against each frontend. Pass `--linker PATH` to run only the executable checks.

## Extending coverage

| Family still open | Property to verify | What an independent complete link can observe |
| --- | --- | --- |
| Visibility-constrained and versioned references | Hidden and versioned references follow their own reporting rules under the ordinary policy switches. | Symbol binding and visibility, diagnostic, exit status, retained relocations |

For each additional family, identify the state its handlers read and write.
A flag that changes state consumed by two families needs a cross-family
property. The driver's spelling tables identify aliases and argument arities.
The semantic rules also need the production handlers and an independent
reference for each frontend.

## ELF argv and scope proofs without linking

Run `python3 verification/cli_replay.py` with Lean 4.36.0 and the workspace
Rust toolchain. It checks the proofs and compares the native
`parse_with_diagnostics_and_program` result with a Lean prediction. Each
mode and policy invocation starts with `entry.o` to keep static search positional. The
parser receives an explicit `ld.bfd` or `ld.lld` name and expanded words.
The probe never opens an object or invokes a linker.

* [CliGroups](../verification/CliGroups.lean) proves lossless partition,
  exact restart and truncation for an arbitrary arity function with one
  word of lookahead. It distinguishes a visible separator from an owned
  one. Replacing the values of a visible option preserves every option
  head if the arity function consumes exactly the proposed values in
  each version. The two value lists need not have the same length.
  The unchanged head matters because a preceding option may inspect
  it. The proof assumes the arity table, including optional operand rules.
* [CliDriver](../verification/CliDriver.lean) specifies the grammar,
  target and semantic switches independently. Its shared selector fragment
  covers separate `-m`, canonical joined GNU emulations, `-o`, `-L`,
  `--threads`, `-threads`, GNU/native `-G`, `--` and inert words. It proves operand shielding, stopping,
  first vs last selector rules and precedence over supplied defaults.
  [Driver replay](../verification/cli_driver_probe.rs) checks the groups
  and the result of `ParserDriver::select` for 50,860 cases. It compares
  the early PE decision with the parser too. Cases include executable
  names, PE defaults, `arm64ecpe`, environment strings, a single or
  doubled `gld` prefix, missing operands and numeric lookahead with UTF-8
  suffixes.
  The shared fragment assumes the same arity before and after a PE switch.
  [CliChoice](../verification/CliChoice.lean) also handles changing
  grammars. It checks membership at the selector's original position in
  the destination partition. Replay covers differing widths for `-heap`,
  `-G`, `--stack` and `--shuffle-sections`, plus `-mllvm`, every GNU CPU
  hint, abbreviated long names with joined values, near misses and non-ASCII names.
  It checks the startup quoting decision when no default is supplied.
  Darwin markers are outside the selector replay.
* [Information requests](../verification/CliInfo.lean) specify GNU’s first
  long request and LLD’s deferred answer, with help taking precedence
  over version. [Native replay](../verification/cli_info_probe.rs) uses
  `parse_link` with ELF selected and stops before linking. Its 2,222
  invocations compare the reply, pending banner or error for all
  sequences of up to three groups. They include hidden switches,
  libraries, direct files, unknown options and empty invocations.
* [CliMode](../verification/CliMode.lean) describes GNU by its most recent
  request and whether shared output has ever been selected. LLD uses the
  presence of shared and partial requests and the last PIE toggle. For
  every finite request list, the state machine returns the first immediate
  conflict or exactly the summary recomputed from the history. LLD checks
  for conflicts only at finalization.
* [CliArgs](../verification/CliArgs.lean) proves that encoding and reading
  an event list preserves it, with arbitrary strings in the separate
  `-o` and `-l` slots. The single-event theorem preserves the entire suffix
  including its errors. Successful evaluation projects to the mode machine.
  Any balanced body preserves its incoming stack. A matching pop restores
  all four local flags and leaves the body's global decisions
  and accumulated operands intact. Finalizing a partial link forces archive
  search without changing library order.
* [CliHistory](../verification/CliHistory.lean) shows that each successful
  evaluation records every library occurrence with exactly the settings
  determined by its prefix. It combines this result with the output history
  theorem for any interleaving of options and nested scopes.
* [Archive groups](../verification/CliBracketState.lean) specify the
  ordinal, GNU nesting depth, library state and first deferred error.
  GNU reports an unmatched group end immediately. LLD keeps the first
  violation of either kind and continues stamping inputs. GNU also
  tracks the first library error independently of group nesting.
  [Multiple definitions](../verification/CliMultiple.lean) describes a
  second driver difference. GNU takes the last request and LLD honors
  any `-z muldefs`, even before `--no-allow-multiple-definition`.
  The [native probe](../verification/cli_bracket_probe.rs) checks
  9,796 invocations, including all delimiter histories through length
  five with an input in every gap, the short group names, option-like
  values, GNU warning counts and static search before and after `-r`.
* [CliDeferred](../verification/CliDeferred.lean) proves that replacing
  pending errors online is equivalent to looking ahead for each slot's
  last occurrence. This covers arbitrary histories, slot types and error
  payloads, and proves the order of all surviving errors. A separate
  [ELF LLD corpus](../verification/CliSlots.lean) tests the selected
  worker count, diagnostic limit and hash style or the first error after
  every sequence of one through four choices from eleven spellings.
* [CliPolicy](../verification/CliPolicy.lean) tracks separate object and
  shared-library preferences, inherited settings, explicit `-z defs` and
  diagnostic actions. The proof shows that moving a diagnostic switch
  across a reporting switch leaves the decision unchanged. CliHistory
  projects arbitrary accepted event lists onto the policy switches alone.
* [The replay](../verification/cli_replay.py) compares output kind and
  name, ordered library names including duplicates, static search,
  whole-archive, as-needed and copy-needed at every library, unresolved preferences
  and diagnostic decisions, or the first error line. Its 43,484 parser
  calls include all output histories through five switches, all triples
  of mode and policy switches, all triples of mode, scope and positional
  switches both nested and interleaved with inputs, and separate operand
  boundaries. The 704 separator and operand tests put conflicting mode
  switches around `--`, `-l` and `-o`. The tab-separated fixtures have no
  embedded tabs or newlines.
* [CliResponse](../verification/CliResponse.lean) proves that both
  canonical writer formats preserve an arbitrary list of byte strings.
  Reading one argument preserves the entire remaining byte stream.
  [Native checks](../verification/cli_response_probe.rs) compare the bytes
  and both the full and borrowed-span readers for GNU POSIX, LLVM POSIX
  and Windows syntax. The 11,958 checks include every non-NUL single byte,
  combinations of syntax bytes, embedded line breaks, repeated arguments
  and runs of up to 64 backslashes around quotes.

The mode and scope grammar includes the canonical words in `CliArgs.words`
and the nine alternative heads in `CliArgs.aliases`. The model rejects
`--copy-dt-needed-entries` for LLD and accepts its disabling form.
The replay exercises the production parser on a finite corpus. Neither
round trips in the model nor agreement on that corpus prove all Rust
spellings. In particular the model reads the whole fragment before
evaluation, so the replay tests missing operands separately from earlier
semantic errors. The ELF parser model omits general spelling normalization,
response-file lookup and recursion, environment defaults, other output
constraints and file lookup. The canonical response reader only needs to handle output
from the writer. Arbitrary hand-written response files are outside that proof.

### What the extracted Rust proofs cover

Build the [pinned Aeneas fork](relr-rust-encode.md#checking-relr-with-the-aeneas-fork)
and run `scripts/check-aeneas.sh ../aeneas --cli`. The full check also
runs this group. It regenerates the Rust definitions, checks the proofs
with warnings as errors, and [audits their dependencies](../verification/aeneas/CliAudit.lean)
for assumptions beyond Lean’s `propext`, `Quot.sound` and `Classical.choice`.

* [Scanning](../verification/aeneas/CliScanRefines.lean) checks the actual
  range arithmetic and iterator. For any arity that fits in `usize`,
  each step consumes precisely the available operands and restarts at
  the next head. For a fixed grammar, if the arity callback and separator
  recognition agree with the specification, the iterator returns its
  exact groups in at most one more call than the length of argv. This
  includes an owned `--`, a visible `--` and truncated final groups.
  [The destination cursor](../verification/aeneas/CliCursorRefines.lean)
  accepts a candidate position exactly at a group boundary in that
  grammar. It cannot skip any later eligible boundary. This matters when
  switching grammars would turn a selector into another flag’s operand.
  The restart proof relates a cached search to a fresh scan from zero.
* [Packed option lookup](../verification/aeneas/CliTrieLookup.lean)
  follows the translated Rust byte loop for any nonempty table. It checks
  each candidate slot's parent, folds only ASCII uppercase for COFF and
  keeps the [longest match](../verification/aeneas/CliTrieChoice.lean)
  independently for each vocabulary. A two-byte joined prefix keeps its
  short-option status until a better match, including an applicable
  double-dash equals form or a complete exact spelling, displaces it.
  [Exact lookup](../verification/aeneas/CliTrieExact.lean) requires a
  complete name before taking the stored operand count. The
  [driver proof](../verification/aeneas/CliSchema.lean) connects both
  operations to the five packed tables. The
  [native path](../verification/aeneas/CliNativeExact.lean) tries the
  combined table, a COFF flag when enabled, then a permitted alias with
  another dash prepended.
* [The five shipped tables](../verification/aeneas/CliShipped.lean)
  come from the Rust arrays extracted by Aeneas. An
  [independent generator](../verification/cli_indexes.py) reads the text
  option lists and labels each occupied slot with the bytes of its
  prefix, the expected base and the match flags. The Lean kernel checks
  [length and every row](../verification/aeneas/CliIndexArray.lean),
  including vacancies, the root and parent edges. A
  [path proof](../verification/aeneas/CliIndexPath.lean) connects those
  labels to byte traversal in both directions. [Exact lookup](../verification/aeneas/CliIndexNames.lean)
  requires the whole spelling and returns its declared operand count and
  driver mask. [Prefix lookup](../verification/aeneas/CliIndexLongest.lean)
  chooses the longest eligible match for each vocabulary. The source
  lists and their translation into labels define the specification.
  A separate native [equivalence test](../crates/bald-driver-options/tests/table_equivalence.rs)
  compares the Rust lookup with a scan of the source option rows.
* [Native and GNU PE names](../verification/aeneas/CliSortedTables.lean)
  come from two smaller tables. Lean checks their byte boundaries, strict
  order, names and bits against [native.txt](../crates/bald-driver-options/src/native.txt)
  and [gnu-pe.txt](../crates/bald-driver-options/src/gnu-pe.txt).
  [Binary search](../verification/aeneas/CliSortedLookup.lean) returns
  the matching bit or the first larger row, including the end position.
  The [native bit](../verification/aeneas/CliExtensions.lean) permits a
  single dash. A long alias can also qualify. In native mode the COFF
  vocabulary can veto either single-dash case. The
  [GNU PE bit](../verification/aeneas/CliPeWidths.lean) gives the exact
  operand count. After a miss only GNU PE can try an abbreviation, and
  the next name must begin with that prefix.
  [The prefix proof](../verification/aeneas/CliPePrefix.lean) checks that
  both copies of the extra vocabulary visit the 71 PE rows in the same
  order. A PE declaration sets the width of a successful expansion.
  If the alias pass selects a GNU name such as `--format` for `--for`,
  the GNU value requirement supplies the width. Neither step inspects
  the next argument. The parser uses the same exact names to protect PE
  spellings from GNU short-option splitting.
* [The operand count proof](../verification/aeneas/CliArityRefines.lean) connects
  the translated `scan::operand_count` to the iterator for all eight
  drivers. [Prefix rules](../verification/aeneas/CliArityPrefix.lean)
  distinguish bare `-L` and `-l` from joined values and account for the
  Darwin `-m` exception and GNU emulation selectors. The shared vocabulary
  and numeric lookahead run before the
  [driver-specific fallbacks](../verification/aeneas/CliArityOrder.lean).
  [Lookup precedence](../verification/aeneas/CliArityTables.lean) checks
  the ELF and MinGW mask bits, native extensions, GNU operand rules and
  which result wins when several tables claim a spelling. The startup
  and visible-mode proofs instantiate the iterator with this function.
* [GNU operand lookup](../verification/aeneas/CliGnuRefines.lean)
  uses the [GNU spelling and argument rows](../crates/bald-args-spelling/src/gnu-options.txt).
  The generated proofs check all 228 names and the 68 requiring values.
  [Collision detection](../verification/aeneas/CliGnuKnown.lean) removes
  all leading dashes and the suffix starting at the first equals. The
  operand scanner removes at most two dashes. It tries exact long names
  subject to the one-dash exceptions, then a possible expanded name, then
  a short letter or cluster. A joined value, even an empty one, rules out
  another operand. For example, `--output` owns one more word, `-output`
  supplies `utput` to `-o`, and `--output=` has already supplied its value.
* [GNU abbreviation eligibility](../verification/aeneas/CliPrefixGuard.lean)
  checks exact names, the 322 single-dash and 479 long spellings, the
  one-byte rule, foreign collisions and extra driver names.
  [The catalogue proof](../verification/aeneas/CliPrefixTable.lean)
  checks every offset, length, spelling and option identity in the Rust
  table against the text rows, including the order of aliases.
  [The selector](../verification/aeneas/CliPrefixScan.lean) filters the
  candidates for each emulation. The first pass accepts a unique spelling.
  With two dashes a missing or ambiguous first pass permits a second
  pass that groups aliases by identity. For example, `-for` is ambiguous
  while `--for` selects `--format`.
  [The combined proof](../verification/aeneas/CliPrefixRun.lean) covers
  any finite sequence of extra names whose clones read the same sequence.
  The ordinary GNU width and validation paths supply no extra names.
  Both these paths and the PE scanner use unknown emulation. Ambiguity
  contributes no expanded name.
  Attaching the original value and formatting errors are outside this proof.
* [File or switch](../verification/aeneas/CliRoleRefines.lean) checks
  the parser’s decision on a decoded argument. The ELF LLD and MinGW
  grammars or an active LLD mode skip empty words. The COFF driver and
  native COFF-only mode can answer help and version requests immediately.
  Only the native and COFF grammars treat a leading slash as a possible
  option prefix. [The path proof](../verification/aeneas/CliPathRefines.lean)
  checks for another slash before the first colon, so `/out/file` is a
  path and `/out:/dir/file` remains a possible option.
  [The combined proof](../verification/aeneas/CliGuardPath.lean) takes
  the active mode and COFF-only state as inputs. For a switch left by the
  COFF error-limit handler, [normalization](../verification/aeneas/CliGuardCoff.lean)
  checks both `/?` and `-?`. Native mode requires a nonempty suffix and
  recognition by the COFF table. Formatting the slash and suffix,
  platform transport and path existence remain outside the proof.
* [The COFF diagnostic limit](../verification/aeneas/CliLimitRoute.lean)
  is checked on the original switch before normalization. Only the
  native and COFF drivers run this handler. A slash or `-?` selects
  COFF mode, while plain `-errorlimit:` requires COFF mode or the
  COFF driver. The [key](../verification/aeneas/CliLimitParse.lean)
  folds ASCII case. The original spelling and the whole value after
  the first colon are preserved, including extra colons. The
  [signed decimal reader](../verification/aeneas/CliLimitCount.lean)
  accepts a minus, rejects a plus and checks the signed 32-bit bounds.
  Negative counts wrap to the machine word size. An invalid count sets
  the live limit to 20 and defers the offending spelling. A valid count
  clears the pending error. The [history proof](../verification/aeneas/CliLimitHistory.lean)
  finds the last claimed switch for any sequence supplied to this handler.
  Other handlers, diagnostic output, the early information-only scan and
  allocation of a rejected spelling remain separate.
* [The control scan](../verification/aeneas/CliControlRun.lean) finds
  candidates for early decisions such as help, version and diagnostic
  limits. A reverse search cuts the slice after the last raw candidate.
  The driver is needed exactly when a candidate occurs after the first
  word. [Truncation](../verification/aeneas/CliControlHeads.lean) is
  sound even for optional operands. A head that loses its lookahead has
  no later candidates. On the forward pass only heads can reach the
  filter, so owned flags and words after an unclaimed `--` cannot affect
  its output. [All eight grammars](../verification/aeneas/CliControlShipped.lean)
  use the shipped tables. The proof assumes the predicate gives a
  consistent answer for each input word and the selector supplies the
  chosen driver when called.
* [Warning controls](../verification/aeneas/CliWarningRun.lean) apply
  for ELF, Mach-O, COFF and MinGW, or when the caller selects LLD
  behavior. Otherwise the scan returns no global setting. Of the
  [recognized switches](../verification/aeneas/CliWarningNames.lean),
  only visible heads accepted by the selected grammar count. The last
  fatal setting wins, including case-insensitive COFF `/WX` and `/WX:NO`.
  Any accepted quiet flag suppresses warnings unless Mach-O ends with
  fatal warnings enabled. The [fold proof](../verification/aeneas/CliControlFold.lean)
  checks Rust's specialized `FilterMap::fold` over the same groups as
  the control scan. It also shows why the fold used by `last()` agrees
  with the iterator model on these groups. The warning proof ends at
  the returned settings, before diagnostics are printed.
* [COFF information replies](../verification/aeneas/CliAnswerPlan.lean)
  use that scan with the selected driver. [Version recovery](../verification/aeneas/CliAnswerHelp.lean)
  requires the COFF driver and a visible, case-insensitive `--version`.
  A visible help alias takes precedence over a COFF version request in
  either order. For COFF help, detailed help and version, only the
  [last visible error limit](../verification/aeneas/CliAnswerLimit.lean)
  is checked. An invalid value passes its original spelling and value to
  the diagnostic formatter. A later valid value clears the error.
  Ordinary replies keep the supplied driver and request. The proof starts
  from the selected driver, decoded words and reply kind, and ends at the
  request, rendering driver and optional error. Rendering and I/O remain
  outside the proof.
* [Switch priority](../verification/aeneas/CliGuardRefines.lean) checks
  late flavor selection, the removed personality option and retries of
  bare gold and mold options before validation. The alias bit is an input.
  Only a validated word can trigger the Mach-O warnings for `-y` and `-i`,
  the MinGW exception for `-O`, or COFF summary reporting.
  [The route proof](../verification/aeneas/CliGuardRun.lean) checks which
  accepted words are omitted from relink arguments. It checks all six
  single-dash GNU conflicts before PE library selection and preparation.
  It distinguishes the decisions to warn, retry, ignore and reject.
  Printing messages, recording relink arguments and consuming a retry
  operand are separate operations.
* [Validation](../verification/aeneas/CliValidateRefines.lean) checks
  rejection and the short joined option bit for every driver. It covers
  [Bald and driver extensions](../verification/aeneas/CliValidateNames.lean),
  the LLVM lookup and [COFF exceptions](../verification/aeneas/CliValidateCoff.lean).
  The [GNU check](../verification/aeneas/CliValidateGnu.lean) separates
  foreign spellings from short options, clusters and long options.
  For example, GNU accepts `-wx` as two switches even though COFF
  recognizes it as a single option. Validation can also let a word
  through for a later handler to reject.
  [PE decisions](../verification/aeneas/CliValidatePe.lean) distinguish
  a MinGW `-T` script from a section address. GNU PE takes a nonempty
  `-l` suffix as a library even when the short bit is clear. MinGW
  requires that bit. [The composition](../verification/aeneas/CliValidateRun.lean)
  uses the parser’s selected grammar for validation, library routing
  and argument preparation. It assumes the word reaches those calls,
  with the supplied spelling, retry status and expansion.
* [The second spelling pass](../verification/aeneas/CliGuardSearch.lean)
  resolves the original spelling before the current one. The
  [mode checks](../verification/aeneas/CliGuardSpellings.lean) disable
  abbreviation under LLD or ld64 syntax. Outside PE, joined `-L` paths
  and joined `-m` emulations without an equals sign are preserved.
  The strict GNU drivers can resolve reserved collisions such as `--arch`.
  The PE search includes the PE names with unknown emulation. The
  other search uses the supplied emulation. A unique expansion selects
  a retry and ambiguity selects an error. Only an unchanged word
  reaches PE single-dash normalization and possible cluster recognition.
  The proof takes the modes, emulation, two spellings and dash formatter
  as inputs. It stops at a retry's selected name, before formatting
  the full word or error message.
* [GNU short clusters](../verification/aeneas/CliClusterRun.lean)
  give an exact long name priority, check all 256 possible flag bytes
  and scan an arbitrary word until the first valued option or error.
  An early `-i` or `-r` is invalid. A value needs warnings silenced
  on entry or by a preceding `-w`. Its offset points at an ASCII option
  letter even for a multibyte operand. The grouping warning distinguishes
  `-sw`, `-ws` and repeated letters.
  [The queue proof](../verification/aeneas/CliClusterQueue.lean)
  connects a recognized word to the next-option iterator. For example,
  `-swLλ` schedules `-s` then `-w` then the valued option with its
  original source, ahead of older work and restored lookahead.
  The theorem assumes enough vector space and takes the formatter for
  the valued word as an input. It describes the order until a handler
  changes the queue. It starts at the call to expand a cluster.
* [The selection loop](../verification/aeneas/CliChoiceRefines.lean)
  keeps two destination indices in an array. Given the next group and
  arity contracts, its result matches the first eligible offer in ELF
  mode or the last in other modes. This covers a missing operand that
  restores the default and arbitrarily many changes in either direction.
  [The reader proof](../verification/aeneas/CliReaderRefines.lean)
  connects both searches and the current grammar’s iterator to the same
  argument list. [Classification](../verification/aeneas/CliOfferRefines.lean)
  uses the extracted reader and group classifier. It checks missing and
  separate values, joined spellings and all sixteen GNU CPU hints.
  [The spelling proof](../verification/aeneas/CliReservedRefines.lean)
  checks the generated single-dash table, the long names and the
  two-dash exceptions against explicit lists. Lookup stops at the first
  `=`, even with UTF-8 in the name or value. Thus `-mllvm=x` keeps its
  long-option meaning, while `-mri-script=x` supplies a target name
  because the script option requires two dashes.
  [Provenance](../verification/CliSource.lean) traces a winning name back
  to an argument or the suffix of a joined argument.
* [Shared startup options](../verification/aeneas/CliCommonRefines.lean)
  checks all 47 names at this stage, including the difference between
  declining a head, taking no operand and always taking a value.
  [Numeric lookahead](../verification/aeneas/CliNumericRefines.lean)
  checks both optional operands and all radix prefixes. GNU `--threads`
  claims `0b22` so the parser can diagnose it, but leaves `0xλ` alone.
  `-G` takes either string because it starts with a digit.
  [UTF-8 boundaries](../verification/aeneas/CliByteBoundary.lean) shows
  the byte splits are safe for all strings within the size limit of
  Aeneas’s string conversion.
* [Worker dispatch](../verification/aeneas/CliThreadRoute.lean) follows the
  required LLVM count, optional GNU lookahead, bare switch, joined count
  and `--no-threads`. [The joined proof](../verification/aeneas/CliValidateThread.lean)
  derives acceptance of every ELF `--threads=` word independently of the
  tables. It follows the entire suffix through normalization, routing and
  the worker update, leaving the next word available. [Unsigned conversion](../verification/aeneas/CliCountRefines.lean)
  checks the complete digit sequence against an arbitrary-precision value
  and the u64 bound using the fork’s model of Rust’s `from_str_radix`.
  [The count proof](../verification/aeneas/CliThreadParse.lean) applies the
  selected grammar, platform width and configured worker limit. ELF LLD
  accepts `0x10` as 16 workers, but its implicit ThinLTO job count requires
  decimal u32 text. [The accessor proof](../verification/aeneas/CliThreadState.lean)
  checks the original spelling and when explicit jobs suppress that error.
  [The history proof](../verification/aeneas/CliThreadHistory.lean)
  covers any sequence of visible ELF LLD joined and separate counts that fits
  the error queue. The last successful count supplies the state. Only the last
  occurrence decides the count diagnostic. It preserves unrelated pending
  errors in order. The proof takes the explicit-jobs answer, formatting and
  the sequence of delivered counts as inputs. Other handlers such as gold’s
  `--thread-count` and COFF’s `/threads` are outside this sequence.
* [Leading flavor selection](../verification/aeneas/CliFlavorRefines.lean)
  checks both exact flag spellings, all twelve case-insensitive values,
  and the five restricted executable names. For example, `--flavor GNU`
  selects `ld.lld`, while `--flavor ld.bfd` selects BFD. Only a permitted
  explicit selection requests removal of the first two arguments. The
  proof separates missing, unknown and incompatible values. An isolated
  target takes priority without consuming those words. The executable
  basename and first two raw words come from the loader. The
  [process replay](../crates/bald-response/tests/replay.rs) also checks
  the loader’s program replacement, argument removal and errors.
* [The driver](../verification/aeneas/CliParserRefines.lean) separates PE
  selection from grammar, LLD semantics, ELF syntax, script lookup and
  GNU PE word size. Only an invocation as `ld` without a PE selection
  can switch to Mach-O through the [Darwin scan](../verification/aeneas/CliDarwinRefines.lean).
  [The spelling check](../verification/aeneas/CliDarwinMarker.lean)
  recognizes eleven exact names and dashed names ending in `_version_min`.
  The prefilter can skip the scan when there is no such spelling.
  Otherwise [a marker must be an option head at the same index](../verification/aeneas/CliDarwinHeads.lean)
  in both interpretations. For example, the three values of
  `-sectcreate -arch -bundle -dylib` do not trigger the override.
  An additional `-dead_strip` after them does. The cached Mach-O cursor
  can skip over several candidate indices without missing a later head.
  [Emulation agreement](../verification/aeneas/CliEmulationRefines.lean)
  proves the two paths agree on PE for any normalized winner and
  default, including every non-PE name and a missing selector.
  [The fast path](../verification/aeneas/CliGateRefines.lean) checks
  the short-circuiting test over the original arguments. Skipping a
  scan [preserves the effective target](../verification/aeneas/CliFilterRefines.lean),
  including the exact PE variant. It may omit a non-PE spelling when
  the default is already non-PE.
  [The combined proof](../verification/aeneas/CliResolveRefines.lean)
  relates both the early scan and the parser to the same unfiltered
  history starting from argv. Only GNU drivers strip one leading `gld`.
  The pre-scan recognizes the joined `-m` form too. For example, in
  `ld.bfd -m gldi386pep -heap --rsp-quoting=windows`, the heap option
  owns the final word. The early response pass used to treat it as a
  quoting switch because it missed PE selection.
* [WebAssembly selection](../verification/aeneas/CliWasmStartup.lean)
  respects an explicit program flavor and the BFD exclusion before
  consulting the arguments. The raw prefilter can skip grammar selection
  entirely. Otherwise [the marker position](../verification/aeneas/CliWasm.lean)
  must be visible in both the selected native grammar and the
  [WebAssembly grammar](../verification/aeneas/CliWasmWords.lean).
  A split `-m wasm32`, `-m wasm64` or `--flavor wasm` also requires the
  native group to own the value. The same holds for `-flavor wasm`.
  The [cursor proof](../verification/aeneas/CliWasmSeek.lean) uses all
  18 names that allow one or two dashes and 27 exact spellings.
  In `--features -mwasm64 -m wasm32` only the second selector counts.
  [The scan](../verification/aeneas/CliWasmRefines.lean) can skip a
  candidate and resume beyond it without losing the later selector.
* [Recognition](../verification/aeneas/CliSwitchRefines.lean) checks all
  22 link-mode spellings after normalization and rejects every nonmember
  at this stage. It distinguishes the extra effects of `--dll` and `-Ur`.
  [Mode history](../verification/aeneas/CliModeRefines.lean) composes the
  ELF constructor, selector and resolver for arbitrary lists of output
  requests. It includes exact conflicts and whether shared was ever seen.
  [Visible output modes](../verification/aeneas/CliVisibleModes.lean)
  connects the startup option iterator, [production dispatch](../crates/bald-args-parse-a/src/link_mode.rs)
  and resolver. For every normalized word the Rust dispatcher calls
  the selector with the specified output request or leaves the mode
  alone. It preserves the parsed tag even on a conflict. For any prefix
  ending at a group boundary, replacing the values as above preserves
  both the output kind and the first mode error. Changing the tail
  after a visible `--` is also immaterial to this scan. This assumes
  normalized heads reach the handler and excludes its other effects,
  such as library search. The native replay checks the parser’s
  separate treatment of `--`. GNU stops,
  while ELF LLD rejects it before resolving pending mode conflicts.
* [The joined-operand proof](../verification/aeneas/CliJoined.lean) checks the
  first equals sign, the 22 names that can split, GNU short exceptions,
  and the lookahead for `-undefined`. An expanded spelling must take its
  value from the original word. [Dash selection](../verification/aeneas/CliCanonical.lean)
  checks the replacement prefix and full retained body. The
  [catalogue proof](../verification/cli_catalogue.py) checks the generated
  lookup against the committed long names for every input and checks
  every name is reachable by its byte length. The native spelling test
  separately compares that file with the parser sources. The same
  lookup checks eligibility for a one-dash alias during startup.
  [Parser preparation](../verification/aeneas/CliPrepare.lean) checks the
  production `ParserDriver::prepare_argument` for every driver, after
  validation. It chooses the original or expanded split, keeps short
  joined options intact and distinguishes ld64's `-undefined` from
  GNU symbol lookup and native lookahead. The
  [GNU short operand proof](../verification/aeneas/CliShortOperand.lean)
  checks the short letters that override PE-only aliases, including
  the exceptions for `base-file` and names shared with GNU.
  [Joined dispatch](../verification/aeneas/CliJoinedRoute.lean) composes
  split, dash selection and ELF dispatch for `--output=`, `--library-path=`
  and `--library=` with any suffix. It preserves the next word and mode
  even for `--output=-shared`. The ELF proof starts at the production
  preparation call with a validated, unexpanded long option. It covers
  both semantic personalities. Formatting a replacement string when one
  is requested remains outside the proof.
* [The parser cursor](../verification/aeneas/CliWordsRefines.lean)
  reads a queued value first and restores a declined lookahead.
  [Head selection](../verification/aeneas/CliHeadRefines.lean) gives a retry
  priority over short options, then reads from the cursor.
  [Operand ownership](../verification/aeneas/CliOperandRefines.lean)
  checks the separate spellings of output, entry, library path, library
  and required LLVM thread count, including missing values, the empty
  LLD output name and ld64's bare `-l`.
  [Sequential dispatch](../verification/aeneas/CliDispatchRefines.lean)
  starts with a normalized ELF argument slice and runs the extracted
  head selector, [route](../crates/bald-args-parse-a/src/link_mode.rs)
  and resolver. It gives the ordered operand instructions and the first
  mode conflict, missing operand, unhandled head or final resolution.
  No arity function is supplied. Changing only owned values preserves
  that terminal decision, even if a value looks like a mode switch.
  For example, `-o -shared -pie` requests PIE, while `-shared -pie`
  requests conflicting modes. This result assumes intervening operand
  instructions succeed. It excludes preprocessing, other handlers and
  effects such as validating a thread count or opening a path.
* [The separator](../verification/aeneas/CliSeparatorRoute.lean) distinguishes
  `--` at a head from `--` taken as a mandatory operand. At a head it
  passes through the mode and operand handler without consuming lookahead.
  Once the [tail handler](../crates/bald-args-parse-c/src/joined.rs) runs,
  [the loop](../verification/aeneas/CliSeparatorRun.lean) consumes through
  the first end of stream or decoding error. Both modes claim native path
  slots. Native mode appends every decoded word as a direct file in order,
  with the flags and group at the separator. The discard mode leaves
  the input list untouched. Transport decoding is a parameter, including
  its state on error. The ordinary path assumes inactive transport and
  needs room for the files only when keeping them.
* [Input state](../verification/aeneas/CliInputsRefines.lean) checks the
  saved fields, successful and empty pops, and the record actually built
  for each input, including group and lazy flags. Pushing requires room
  in the stack. A later pop preserves intervening edits to other fields.
* [Policy](../verification/aeneas/CliPolicyRefines.lean) relates the
  unresolved-symbol setters to the flag history, then checks defaults,
  the observable policy, and the diagnostic action.
* [Slot selection](../verification/aeneas/CliSlotGrammar.lean) checks the
  parser's last-occurrence grammar and its per-word filter for every
  driver. [Spelling lookup](../verification/aeneas/CliSlotRefines.lean)
  checks the extracted slot function on arbitrary words, including
  joined optimization levels, the first operand delimiter, COFF case
  folding, `/brepro` and the five MinGW translations. The proof uses
  [byte-level string laws](../verification/aeneas/CliText.lean) for the
  fork's literal patterns.
  [The deferred error proof](../verification/aeneas/CliDeferredRefines.lean)
  checks begin, reject and finish for arbitrary error payloads.
  [The mixed-history proof](../verification/aeneas/CliDiagnostics.lean) covers
  handled words after normalization and their supplied validation results.
  With room for the occurrences, the first unregistered failure takes
  precedence over all deferred errors. Otherwise the earliest surviving
  failure is the first one with no later occurrence for its destination.
  For example, `--threads=x --threads=2` clears the first error.
  A declined COFF word leaves the queue alone. A claimed one
  replaces only its own errors, including translated MinGW errors for
  the same destination. Disabling map or PDB output removes exactly
  the corresponding errors.
* [The archive proof](../verification/aeneas/CliArchiveRefines.lean)
  checks the extracted constructor and transitions over arbitrary
  delimiter histories, including both checked 32-bit counters and the
  GNU stray-end error. On error only the reported message is observed.
  The [diagnostic proof](../verification/aeneas/CliBracketRefines.lean)
  relates both first errors to the full list of violations. The input
  group, lazy bit and unclosed GNU depth are checked separately, including
  the COFF lazy override. [The duplicate definitions proof](../verification/aeneas/CliMultipleRefines.lean)
  checks the result of the two long-option setters and the `-z` setter
  against the history rule in both drivers.
* [Final library search](../verification/aeneas/CliFinishRefines.lean)
  proves that the final relocatable decision forces archive search on
  every input. All other fields and the order are preserved. With any
  other final mode the entire slice is unchanged. The proof follows
  each delimiter history into the Rust input constructor. For an
  ordered sequence of snapshots with matching group states, it checks
  the complete list of constructed and finalized records.
  The loop and constructor use the same translated Rust input record.
  The input kind is an opaque parameter. The proof retains it unchanged,
  including any borrowed filename, without inspecting its contents.
* [Help and version](../verification/aeneas/CliInfoRefines.lean) checks
  all normalized words against the extracted handler. It proves the
  reply or deferred state over an arbitrary list of heads that reach
  this stage. Unrecognized words leave both fields alone. A second
  theorem checks the short-version decision, including the actual
  iterator over input records. With only libraries, `-v` stops in ELF
  LLD mode and continues in GNU mode. The proof takes the earlier
  parser decisions as given. Other errors, final rendering and writing
  the banner are exercised separately or outside the model.
* [Quoting](../verification/CliQuote.lean) specifies the last valid,
  visible `--rsp-quoting` request. Missing or invalid values leave the
  previous request intact during expansion. The [extracted decision
  proof](../verification/aeneas/CliQuoteRefines.lean) checks both
  spellings, separate and joined, and the COFF restriction to double-dash
  joined forms. It folds Rust's classifier and update over the visible
  heads. A reverse search for the last possible control plus one word
  gives the same result as processing all arguments, including the
  no-candidate case. The operand count proof shows both separate
  spellings request exactly one value. The extracted mode choice then covers
  Windows hosts, MSVC syntax, explicit drivers, GNU response semantics
  and all three possible quoting requests. The model supplies the loop,
  reverse search and other startup controls.
  [The startup proof](../verification/aeneas/CliStartupRefines.lean)
  puts the target choice, Darwin and WebAssembly scans and quoting scan
  on one argv. On the inference path it checks the WebAssembly override
  when enabled and uses the resulting grammar to skip operands. For
  example, `--features --rsp-quoting=windows` hides the request under
  WebAssembly rules. Program metadata, fallback and eligibility for
  inference are inputs. The proof supplies the UTF-8 conversion, separator
  test and the closures over the same argument list.
* [Response table verification](../verification/aeneas/CliTableRefines.lean) checks
  the initializer loop and lookup for every byte in both POSIX dialects.
  The native replay also compares all 512 entries. [Transition verification](../verification/aeneas/CliBytesRefines.lean)
  checks the POSIX quote, whitespace and escape decisions with a successful
  lookahead, and the Windows quote and backslash rules. [Writing](../verification/aeneas/CliWriterRefines.lean)
  folds the extracted byte and close functions and proves that the
  canonical reader recovers every argument when twice each word length
  fits in `usize`. The fold supplies the framing, expands slash runs and
  uses lists for the combined wire.

These proofs cover individual decisions and specified compositions.
The check preserves the translated Rust bodies and parameterizes external
types for paths, input kinds, native argv and errors. The
[validation and operand proofs](../verification/aeneas/CliShippedRun.lean)
instantiate the generic lookup functions with all five extracted arrays.
The combined proof explicitly
supplies the small adapter that closes the two extracted callbacks over
argv and connects the parser to the extracted selector. The adapter itself,
top-level dispatch, program-name and environment lookup, full response-file
reader loops, allocation and I/O remain outside these theorems. The replay
tests the connections through the native parser.
