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
