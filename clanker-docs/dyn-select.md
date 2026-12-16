# From a link-time provider to a versioned import

[The Rust control-flow proof](dyn-rust.md) checks the retention loop
and nested provider lookup directly against textual MIR. [The combined
checker](dyn-link.md) adds archive and GC demand, forced inputs and
competition with regular definitions.

When a client refers to `f`, which library supplies it and which version
does the output request? This proof concerns Bald's link order. A loader
can later interpose a different definition.

## Selection

[DynSelect](../verification/DynSelect.lean) keeps DSO indices separate
from SONAMEs. With distinct indices, `same_identity` proves that two
identity keys agree exactly when their SONAMEs match. `unique` and
`first` show that direct retention keeps the first used occurrence of
each name. An earlier occurrence may have been unused.

For arbitrary retained lists, the proof covers these decisions.

* GNU mode keeps original dynamic metadata when the provider remains.
  LLD mode demotes a weak reference when its earlier provider disappears,
  even if a replacement is available.
* A new search returns the first matching definition and proves that all
  earlier libraries miss. A literal key takes precedence. A double-at
  spelling can fall back to the base spelling only if the selected
  version agrees. Importing a GNU IFUNC produces type FUNC.
* On a miss, GNU mode consults the first matching typed reference, ignoring
  dependency names and untyped references. LLD mode uses the unresolved
  symbol's type.
* For a search hit, `requirement` proves the version key and weak bit,
  including GNU's exclusion of indirect and copied providers.
  `publication` connects an eligible version to
  [the version writer](../verification/DynLayoutWriter.lean). Given
  distinct indices, admissible surrounding items and enough version
  indices, the word read back from the queued stores equals the final
  index for that provider and version, including later strengthening.

[DynSelectImage](../verification/DynSelectImage.lean) constructs keys
and references from checked x86-64 ELF images. Default definitions
supply both a base and an explicit version spelling. `physical` and
`derived` recover the defining row and its mapped size field, type and
version. [DynSelectInput](../verification/DynSelectInput.lean) reads
global undefined symbols from absolute data relocations in an ET_REL
client. The direct demand rule activates the first winner for each
regular strong reference. `keep_winner` proves retention when no earlier
input shares that SONAME. The replay also tests repeated SONAMEs.

## Connection to Rust and linked files

[The extractor](../verification/dyn_select.py) checks 24 normal MIR
graphs across six crates. It projects selected conditional edges, type
tests and filters into [DynSelectMir](../verification/DynSelectMir.lean).
Swapping each of 12 branches changes the generated definitions.
The iterator contracts, mapping from compiler locals to predicates,
and lookup and identity models are reviewed inputs to this translation.
A graph digest detects change but supplies no semantic proof of its own.

[The Rust probe](../verification/dyn_select_probe.rs) uses Bald's parser,
identity computation and metadata selection. The harness inserts the
private `retained_direct` function verbatim. Across four providers,
including two named A.so, it enumerates 16 use masks, both linker
policies, strong and weak references, five prior-provider choices and
eight symbol spellings. The prior metadata deliberately has a distinctive
type and size. [The Lean replay](../verification/DynSelectReplay.lean)
compares all 2,560 results and all identity and retention lists.

A separate matrix links the client in both policy modes, with and
without `--as-needed`, in four library orders. The replay derives the
demands from the object, checks DT_NEEDED order, imported names and types,
the complete version word sequence and each version's provider and
spelling. Dropping all providers or swapping the two valid version
indices must fail for every file. The altered files must still parse.

## Scope and reproduction

The direct demand rule assumes a regular object before the DSOs,
with no intervening definitions or archives. Full as-needed policy
with forced roots, weak inputs, COMMON, groups and GC remains separate.
The fixtures use canonical global symbol tables and one definition per
lookup key within each DSO. The model assumes these keys agree with
Bald's section-based lookup. The metadata theorem stops at
`selected_metadata`. Later transformations of unresolved imports,
arbitrary symbol orderings, general version scripts and a proof of
the MIR translator remain open. The client replay uses two imported
data words and one export.

With the dependencies compiled on LEAN_PATH, run these commands from
the repository root.

```sh
python3 verification/dyn_select.py
python3 verification/dyn_select_native.py --linker target/debug/bald-elf
```
