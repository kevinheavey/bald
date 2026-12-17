# Eager x86-64 binding across shared objects

[Versioned binding across a dependency graph](dyn-group.md) extends
this initial result to DT_NEEDED discovery and non-leaf libraries.

Two libraries define the same data and function symbols. Which pointers
change when the libraries trade places in the global scope?

[Relr.Dynamic.rebind](../verification/RelrDynamic.lean) answers for any
two accepted scopes, the same importer bytes, manifest and load bias,
and any permutation of the importer's operations in each run. A word
changes **if and only if** the address selected for its import changes
modulo 2⁶⁴. The relative words are independent of scope. The result also
covers replacing a library at the same address, in which case its code
can change while a pointer to it stays the same.

## What Lean checks

[Relr.Dynamic.group](../verification/RelrDynamicElf.lean) starts from an
accepted consumer file, an ordered list of provider files with their
load biases and a manifest of intended relocations in site order. The
reader uses program headers and dynamic tags. It recovers provider
exports from DT_SYMTAB and DT_STRTAB, taking the symbol count from
DT_HASH. It checks that each provider name is unique within that file
and that its symbol index is reachable from the corresponding SysV
hash bucket. The search scope concatenates the exports in provider
order. A selected symbol must have a matching name with no earlier
match, as proved by `winner`.

The consumer reader decodes RELR, RELA and PLT RELA, checks the
DT_RELACOUNT prefix, and translates undefined global symbol indices to
name bytes. The certificate compares the entire operation list with the
manifest after sorting. It rejects missing definitions, repeated sites,
overlapping eight-byte fields and mismatched addends.

For every importer bias B and every permutation of these decoded
operations, `sound` proves exactly one visit per declared word, the
following final values modulo 2⁶⁴, and preservation of every byte
outside the declared intervals. S is the selected process address.

| Relocation | Final word | Source of addend A |
| --- | --- | --- |
| RELR | B + A | Mapped bytes read when the step executes |
| R_X86_64_RELATIVE | B + A | RELA row |
| R_X86_64_64 | S + A | RELA row, including negative bit patterns |
| R_X86_64_GLOB_DAT | S | Requires zero addend |
| R_X86_64_JUMP_SLOT | S | Requires zero addend |

## Native check

[The fixture](../verification/relr_dynamic.py) links all three DSOs
with Bald. Separate Linux processes load the providers in opposite
orders with RTLD_GLOBAL and load the consumer with RTLD_NOW. A GOT
load followed by a PLT tail call must return 101 or 202 according to
the chosen provider. [Replay](../verification/RelrDynamicReplay.lean)
compares the decoded definitions with dlsym and all five relocated
words with live memory, in forward and reverse model schedules. The
fixture gets site locations from section addresses and the assembly.
It includes an unaligned relative word and an absolute addend of −7.

Each order exercises 14 rejection checks covering a damaged provider
hash, missing definitions, an incomplete manifest, duplicate and
partially overlapping sites, both relative addends, an import name,
a PLT kind and symbol index, DT_RELACOUNT and the packed table.
In separate proof mutations, adding B to S + A and searching the
reversed scope each failed at the ABI equation proof.

Run `scripts/check-relr-proof.sh --images` for the integrated suite.
For just this fixture, use Lean 4.12.0, the pinned Rust toolchain,
GNU binutils and Python 3 on glibc Linux x86-64 from the repository root.

```sh
set -e
export LEAN_PATH="$(mktemp -d)"
(
    cd verification
    for m in RelrCodec RelrHistory RelrScan RelrRefinement RelrDecisions \
        RelrStoreCore RelrStoreReads RelrStore RelrMapping RelrMixed RelrElf RelrChecked RelrDynamic RelrDynamicElf
    do
        lean -DwarningAsError=true -o "$LEAN_PATH/$m.olean" "$m.lean"
    done
)
cargo build --locked -p bald-elf --no-default-features
python3 verification/relr_dynamic.py --linker "${CARGO_TARGET_DIR:-target}/debug/bald-elf"
```

## Limits

The theorem uses the executable reader's interpretation of the files,
a supplied relocation manifest, provider order and biases. It assumes
ordinary unversioned strong definitions in leaf DSOs, stable initial
mappings and eager binding. It models the listed writes in the consumer,
excluding unrelated loader bookkeeping. The reader checks reachability
of exports but does not establish general hash table validity. The result
does not derive the intended relocations from input objects or the
scope from DT_NEEDED. It excludes lazy binding, weak imports, TLS,
IFUNC, symbol versions and general loader or machine execution.
The native run tests one concrete instruction sequence. The separate
[relative-only history theorem](relr-pipeline.md) has not yet been
extended to these symbolic imports.
