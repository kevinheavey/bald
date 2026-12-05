# ELF command-line interaction verification

## Unresolved symbols

An unresolved reference can come from a regular object or from a shared
library used as input. Each source has its own policy. The last option
addressing that source wins. Until one is given, executables diagnose the
reference and shared outputs permit it. This claim concerns ordinary strong,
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

The induction covers the policy setters. The finite links cover token
recognition, finalization, diagnostic emission and output together. Other
options that affect the eventual diagnostic include output-mode changes,
warning severity, `--require-defined`, and symbol visibility.

## Extending coverage

| Family still open | Property to verify | What an independent complete link can observe |
| --- | --- | --- |
| Input scopes and library search | Each operand captures its own `-Bstatic`/`-Bdynamic`, `--as-needed`, and `--whole-archive` settings. Nested `--push-state` and `--pop-state` restore saved settings. | Which archive member supplied a symbol, which shared libraries occur in `DT_NEEDED`, and the diagnostic for an unmatched pop |
| Output mode | `-r`, `-shared`, `-pie` and `-no-pie` obey each frontend's precedence and conflict rules. GNU's earlier `-shared` can also affect subsequent undefined references. | ELF type, interpreter, conflicting-option diagnostic and unresolved-reference outcome |
| Diagnostic severity and output retention | Reporting policy combines correctly with `--warn-unresolved-symbols`, `--error-unresolved-symbols`, `--fatal-warnings` and `--noinhibit-exec`. | Symbol named, severity, exit status and whether a usable file was written |

For each additional family, identify the state its handlers read and write.
A flag that changes state consumed by two families needs a cross-family
property. The driver's spelling tables identify aliases and argument arities.
The semantic rules also need the production handlers and an independent
reference for each frontend.
