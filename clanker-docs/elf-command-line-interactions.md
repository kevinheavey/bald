# ELF command-line interaction verification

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

The Kani base case checks the production default. The induction step takes
all encodings of a valid prior policy and applies one more option using the
methods called by the real parser. A separate two-field specification checks
that both settings have the expected meaning. This proves the policy update
for any finite ordering or repetition of the eight effects in the table.
GNU and LLD parsing both call those methods.

The complete-link checker reaches every pair of prior settings (default,
report or ignore on each axis). From each pair it exercises 13 command-line
spellings, including joined and separate `--unresolved-symbols` arguments,
plus the empty command-line policy. It links each sequence as an executable
and as a shared library, with the missing symbol in each of the two kinds of
input. It checks every outcome independently on Bald's GNU and LLD drivers,
GNU ld and LLVM LLD. A success must produce the requested ELF kind and retain
the input that references the missing symbol. An error must name the missing
symbol and leave no output. These are 472 scenarios and 1,888 linker runs.

### GNU output-mode history

GNU ld keeps the permissive default from `-shared` when `-pie` or `-no-pie`
switches the output back to an executable. An explicit option for one source
of references overrides only that source. For example, with
`-shared -no-pie -z defs`, a missing symbol in a regular object is an error.
The same missing symbol in an input shared library is permitted. Bald formerly
rejected both. The policy-setter proof passed on that implementation because
the discrepancy arose when the parser finalized the settings.

A third Kani harness checks the production finalizer against the rule above
for every prior policy encoding admitted by the induction, every possible
shared-mode history flag and each final executable, PIE or shared output. It
checks the resulting object policy and calls the production predicate for
reporting a shared library's missing symbol. Kani fails the latter assertion
on the original implementation. The harness assumes the parser's mode-history
flags describe the command line.

The complete-link check exercises that boundary. It reaches all 45 combinations
of output-mode history and unresolved-symbol policy, then tries each of the
three mode flags and eight policy effects as the next option. Including the
empty sequence, this gives 496 command lines, each tested with the reference
in an object and in a DSO, on Bald in GNU mode and GNU ld. The checker reads
the ELF type and the PIE flag as well as the diagnostics. The 1,984 additional
links bring the suite to 3,872. Relocatable links, warning severity, forced
undefined names and non-default visibility are outside this proof.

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
their values. The proof uses the following pairs and defaults from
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

The base harness checks Bald's defaults. The step starts with eight arbitrary
policy values and symbolically chooses any of the 16 keywords. It calls the
production keyword handler, checks for errors and unknown-option warnings, and
compares all eight resulting values with the single change allowed by the
rule. Together the checks cover any finite sequence of these keywords for
the eight observed settings. The executable check below exercises the COPY
relocation consequence of that rule.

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
positive spelling. `--linker PATH` runs only the executable cases.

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
The ordinary binding proof independently checks definition selection with
either permission and either linker personality. For direct, unversioned
strong and weak section definitions it checks the exact winning file and
symbol index and whether a duplicate needs reporting. The CLI-to-resolver
wiring and the emitted executable are exercised by complete links.

Run `python3 scripts/verify-elf-multiple-definitions.py` on x86-64 Linux with
Kani, GNU as, LLVM LLD and an executable temporary directory. It runs all four
harnesses and 640 links: 40 option sequences of length zero through three,
four pairs of strong/weak providers, both input orders, on Bald and LLD.
Each accepted image must execute the correct provider. Rejections must name
both providers and leave the output path absent. Use `--linker PATH` for just
the complete links. The ELF GNU driver has its own option grammar; GNU ld
2.44 rejects the negative long spelling.

## Extending coverage

| Family still open | Property to verify | What an independent complete link can observe |
| --- | --- | --- |
| Relocatable output and mode conflicts | `-r` interacts with `-shared`, `-pie` and `-no-pie` according to each frontend's precedence and conflict rules. | ELF type, interpreter and conflicting-option diagnostic |
| Diagnostic severity and output retention | Reporting policy combines correctly with `--warn-unresolved-symbols`, `--error-unresolved-symbols`, `--fatal-warnings` and `--noinhibit-exec`. | Symbol named, severity, exit status and whether a usable file was written |

For each additional family, identify the state its handlers read and write.
A flag that changes state consumed by two families needs a cross-family
property. The driver's spelling tables identify aliases and argument arities.
The semantic rules also need the production handlers and an independent
reference for each frontend.
