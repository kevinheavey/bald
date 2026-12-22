# Checking linker scripts against emitted ELF files

`Relr.Dynamic.Script.verify` takes the linker personality, ET_REL byte arrays,
the literal script source and the output ELF bytes. It computes a layout from
the first three arguments **before** reading the output. The caller supplies
no expression trees, selector results, orphan positions, section addresses or
symbol values. For links with section garbage collection, `gcVerify`
also takes a GC policy containing the linker personality, exports,
named roots and marker settings. File-qualified rules require a final
array of input origins in object order. The same [file filter](../verification/DynScriptFiles.lean)
applies during GC and placement. Missing names fail verification.

The [static reference linker](link-reference.md#script-placement) uses
the same parser, expressions, selectors, KEEP matches and GNU orphan
ordering to place live inputs and emit an executable. It adds a
[forward-reference pass](../verification/LinkReferenceScriptForward.lean)
that checks the final placement against its own definitions.

## What the Lean proofs establish

* [DynScriptParse](../verification/DynScriptParse.lean) partitions source
  characters into nonempty lexemes. `source` accounts for comments and
  whitespace before filtering. For every successful expression parse,
  `faithful` reconstructs the entire retained token sequence, including
  grouping, calls, unary operators and conditionals. `rightmost` gives the
  local precedence tie rule. The [operator table](../verification/DynScriptTable.lean)
  specifies all 18 spellings and their enum indices. The
  [Aeneas proof](../verification/aeneas/DynScriptOps.lean) checks
  `binary_operator` on every byte slice given the discard callback's answer.
  It proves the tag, precedence and number of bytes consumed, including
  the cases that produce no operator. Two-byte matches come first, so
  `<<=` and `>>=` consume a shift and leave the equals sign. The single-byte
  fallback rejects `+=`, `-=`, `*=`, `/=`, `&=` and `|=`.
  For complete operator tokens, the proof connects the same table used
  by the standalone interpreter to the translated Rust function.
* [DynScriptEval](../verification/DynScriptEval.lean) reuses the arithmetic
  in [DynPlaceScriptMir](../verification/DynPlaceScriptMir.lean) and carries
  the symbol's section through evaluation. `restored` proves that publishing
  a rebased symbol recovers its address and owner. `body_number` distinguishes
  GNU section-relative literals from LLD absolute literals. `addition`,
  `subtract`, `lld_reject`, `forced` and `choose` cover arithmetic, address
  ownership, ABSOLUTE and conditional selection. `computed` connects a
  successful source evaluation to the parsed tree and its published value.
* [DynScriptGlob](../verification/DynScriptGlob.lean) proves that a
  wildcard match accepts precisely the strings described by its atoms.
  A star matches any sequence, including none. Other atoms consume one
  character. The [parser](../verification/DynScriptPatterns.lean) keeps
  word boundaries for these patterns and quoted section names.
* [DynScriptOrder](../verification/DynScriptOrder.lean) discovers unclaimed
  inputs, places them by GNU section class or LLD rank proximity and preserves
  the original command order and exact command multiplicities (`inventory`).
  `closest` proves the LLD search attains the maximum proximity among its
  candidates. `sorted_perm` proves that sorting a selector's matches
  preserves all occurrences, including with nested sort keys.
* [DynScriptMemory](../verification/DynScriptMemory.lean) selects
  a declared bank, suggests an aligned start and advances its cursor.
  `spent` gives the accepted [region operation](dyn-region.md) and
  the bounds for the complete output. Explicit VMA placement also pays
  for the gap from the old cursor.
* [DynScriptClaims](../verification/DynScriptClaims.lean) proves
  `first_match` and `covered`. Every successfully parsed script, in either
  mode, selects a permutation of the input occurrences after orphan
  insertion. This holds even before layout or the final exhaustion check.
  `exhausted` connects the result to the stateful interpreter. Overlapping
  selectors consume a matching input only at the first match. Equal names
  do not erase multiplicity. `gcVerified` derives the input graph from
  the supplied objects using [DynGcElf](../verification/DynGcElf.lean).
  It adds KEEP matches to the roots, executes the script over exactly the
  reachable ordinary inputs and checks the resulting image. `keep_root`
  proves retention of every matching input.
* [DynScriptAssign](../verification/DynScriptAssign.lean) proves which
  value compound assignments read. The interpreter drops shadowed bindings
  before checking the ELF symbol table. Lookup of other names is unchanged.
* [DynScriptPlan](../verification/DynScriptPlan.lean) executes standalone
  assignments and output descriptions, consumes aligned inputs, moves the
  location counter, and emits BYTE, SHORT, LONG, QUAD and SQUAD data.
  `assertion` proves that an in-body ASSERT succeeds without changing the
  state exactly when its expression evaluates to a nonzero value. `binding`
  proves lookup and preservation of unrelated symbols. `ordered` establishes
  aligned, pairwise disjoint virtual ranges within the 64-bit address space for a
  successful walk starting from an ordered state.
* [DynScriptImage](../verification/DynScriptImage.lean) proves `verified`
  for every accepted image. The plan is ordered and matches the allocated
  section list in length and order. `payload` gives equality of each name,
  address, size, type, alignment and file-backed byte sequence. `assigned` witnesses
  each script symbol in the ELF table with global binding, the predicted
  value and the actual owner section index or SHN_ABS.

## Reproduce the checks

With the proof modules compiled on `LEAN_PATH` and the debug linker built,
run these from the repository root.

```sh
scripts/check-aeneas.sh /path/to/aeneas
python3 verification/dyn_script_native.py --linker "$PWD/target/debug/bald-elf"
```

The first command needs the [pinned fork](aeneas.md). It checks the
parser proof, including `wrongRank`, which rules out any different
precedence on a recognized token with discard disabled.
The second builds a
[Rust probe](../verification/dyn_script_probe.rs) against
`parse_expression_for` and `eval_in`. It compares 706 expressions in two
personalities and two scopes, including all 324 ordered operator pairs.
The [replay](../verification/DynScriptReplay.lean) compares success or
failure, numeric result and symbol owner. It then checks 48 native links
using four input variants, three sets of selectors, two base offsets and
both personalities. The matrix covers 240 sections and 768 assignments.
Twenty-four links combine an output alignment of 64 with an input
alignment of 8. They test both the default section fill and a later
`FILL` command. The GNU and LLD modes publish different values for
`ALIGNOF` here, which a generated two-byte field also records.
The replay rejects 2,864 changes to input names, section addresses, sizes, alignments, bytes, symbol values,
owner indices, script text and GC mode. Sixteen links include dead sections
and KEEP selectors under `--gc-sections`. Changing dead data preserves all
sixteen accepted images. Eight also use MEMORY banks. Shortening a
bank or redirecting a section to a missing one fails replay.
Another 48 native invocations check that a false
in-body ASSERT fails with the specified message.

## Scope

The operator proof relies on the Rust compiler, Charon, Aeneas and the
standard library models. The other parser and evaluator comparisons use
native executions. The expression round trip proves token preservation.
It does not establish equivalence to every Rust parser decision or
diagnostic.

The composed grammar reads an optional MEMORY block followed by one
SECTIONS block. Origin and length expressions use GNU numeric rules and
can query earlier regions. The [declaration proofs](../verification/DynScriptBankProofs.lean)
account for the tokens of each bound, relate both values to the expression
evaluator and establish distinct names and initial cursors at the origins. Outputs may name
a region with `>name` or use the first matching attribute list.
[REGION_ALIAS](../verification/DynScriptBankAliases.lean) resolves before
placement. Only bank operands in the parsed commands and expressions
use the aliases, so a symbol with the same spelling keeps its value.
An output can specify `ALIGN(expr)` after the colon and any `AT(expr)`.
A following `SUBALIGN(expr)` overrides individual input alignments after
selection and sorting. Its constant expression can refer to memory
banks. GNU rounds nonpowers up, while LLD accepts zero or a power of
two. The [alignment proofs](../verification/DynScriptAlignment.lean)
characterize the smallest suitable exponent for both attributes.
The SECTIONS block accepts assignments, explicit
or implicit output addresses, exact names, general glob patterns, multiple
patterns within a selector, object and archive-member patterns, EXCLUDE_FILE, KEEP, /DISCARD/,
top-level and in-body ASSERT with a simple quoted
message, data commands and `(NOLOAD)` sections. NOLOAD allows NOBITS
inputs and reserves space with the location counter. It rejects
initialized inputs and data commands. Sort keys include SORT, SORT_BY_NAME,
SORT_BY_ALIGNMENT, SORT_BY_INIT_PRIORITY, REVERSE and SORT_NONE. Names use letters, digits,
dots, underscores and dollar signs. Evaluation uses the current
environment in source order. `ORIGIN` and `LENGTH` query the declared
banks. `AT(expr)` and `AT>name` set a separate load address for
`LOADADDR`. [Named load cursors](../verification/DynScriptLoad.lean)
use the current ROM cursor in GNU mode. LLD mode also accounts for
alignment and charges the bank for NOBITS. Both check the initialized
ranges for overlap. The standalone planner uses zero header size.
The planner uses [Merge.inputs](../verification/DynMergeImage.lean)
for nonempty allocated PROGBITS and NOBITS inputs with neither SHF_MERGE
nor SHF_EXCLUDE. It copies raw input bytes and limits each in-body
location-counter gap to 1 MiB. Gaps default to zero. A trailer `=expr`
sets the initial [fill pattern](../verification/DynScriptFill.lean)
and `FILL(expr)` changes it for later advances and alignment gaps.
GNU hexadecimal literals retain all written digits, including leading
zeros and an implicit high zero nibble for an odd length. Arithmetic
expressions use the low four bytes in big-endian order.

A `/DISCARD/` rule consumes matching inputs left by earlier selectors.
`discarded_dead` proves that the GC graph cannot reach a discarded
input. An output that consumes no bytes leaves no section row and
does not advance the placement cursor. The standalone interpreter
still checks the body expressions and records the section size.

Further work for the standalone interpreter includes PROVIDE, INCLUDE,
INSERT, forward references, special orphan policies, overlays and declared
program headers. The [reference linker](link-reference.md#script-placement)
also checks the load address against the emitted program table.
The image predicate here covers section data and script-assigned symbols.
Relocation, relaxation, generated sections, segment permissions, file
offset policy, and exclusion of extra ELF symbols need their own checks.
