# Resolving an ordinary dynamic relocation

For an old unversioned consumer, a provider's `f@V1` at version index 2
can win over its newer `f@@V2`. If that same provider also has an
unversioned definition, the first of the unversioned and index-2 rows
in the active hash chain wins. Swapping two SysV chain links can
therefore change the pointer without changing any symbol table entry.

[DynResolve.lean](../verification/DynResolve.lean) follows the eager
relocation policy in glibc 2.41
[check_match and do_lookup_x](https://github.com/bminor/glibc/blob/release/2.41/master/elf/dl-lookup.c)
and [resolve_map](https://github.com/bminor/glibc/blob/release/2.41/master/elf/dl-reloc.c).
Its scope lists objects in lookup order and rows within each object
in active hash order. Each reference carries its own object's dynamic
symbol row. The caller supplies addresses and the interpretation of
symbol types, visibility and versions.

## Definition selection

`object_iff` proves that a winner within an object has one of two
positional justifications. An immediate match has no earlier immediate
match in the same chain. Otherwise there must be exactly one deferred
match. Even two equal deferred rows count separately. An object with
no winner leaves the lookup open for the next object.

| Relocation request | Immediate matches | Deferred matches |
| --- | --- | --- |
| Unversioned, including zero version hash | No provider versions, a global unversioned row or index 2, including a hidden alias | A nonhidden higher version |
| Named version | No provider versions or the exact version name | A global unversioned row in a versioned object, only when both the request and the candidate allow fallback |

Names are compared as bytes. Numerical indices belong to one object.
The request's hidden bit comes from Vernaux.vna_other for imports.
Definitions have no hidden request flag. A candidate's hidden bit comes
from VERSYM. A global row with VERSYM 0x8001 wins immediately for an
unversioned relocation and cannot be a fallback for a named import.

`selected_objects` proves selection of the first object with an eligible
winner. Visibility is checked after intra-object selection. If that
winner is local, internal or hidden, the loader skips its entire object.
`symbolic_priority` proves that DT_SYMBOLIC or DF_SYMBOLIC puts the requester first. References bound
locally by binding or visibility, including a provider's own protected
definition, use their own process address.

`resolve_iff` covers ordinary first-definition binding, including weak
definitions. A lookup miss gives zero for weak binding and fails for
strong binding. A weak version requirement is a separate decision in
[the group checker](dyn-group.md). `resolveWith_iff` additionally
covers LD_DYNAMIC_WEAK, which prefers the first strong candidate and
retains the first weak one as a fallback. The combined relocation
certificate carries the chosen policy in its type. Passing true as the
last argument to `verify`, `verifySelected` or `verifyGlibc` enables
dynamic weak binding throughout the group. Omitting the argument uses
ordinary binding. `program_sound` covers both modes in any relocation
order. `Program.loaded_sound` covers the canonical byte replay and
`winner_indexed_with` covers the active definition's hash reachability.

The result concerns eager ordinary data and function references in
the supported image subset. It does not describe dlsym, lazy PLT
resolution, TLS, IFUNC, GNU unique symbols or runtime namespace changes.

## Reproduction

With the proof modules compiled on LEAN_PATH, run the checker on
x86-64 glibc Linux with GNU binutils and the pinned Rust compiler.

```sh
lean -DwarningAsError=true verification/DynResolve.lean
cargo build --locked -p bald-elf --no-default-features
python3 verification/dyn_interposition.py --linker target/debug/bald-elf
```

[The fixture](../verification/dyn_interposition.py) builds three shared
objects for each of 16 cases. It changes individual ELF fields when
needed to isolate loader behavior, retaining a single ABS64 relocation.
Fresh processes read the relocated pointer, check its target value
and report actual file biases. [Lean replay](../verification/DynInterposition.lean)
compares the pointer with the relocated word read from the certified
byte image using the selected mode. Cases include both
symbolic forms, weak version admission across an upgrade, hidden
request and candidate bits, both weak lookup modes, allocated STT_COMMON,
SysV chain reversals, disagreement between GNU and SysV order, a hidden
winner, and two deferred rows with no immediate winner.

The module includes 38 Lean examples. Nine temporary mutations broke
the intended proofs. Dropping legacy priority, inverting version equality
and skipping interposition broke `immediate_iff`. Ignoring the hidden
request bit broke `deferred_iff`. Reversing chain order and taking the
first deferred match broke `object_iff`. Inverting the dynamic weak mode
broke `selected_iff`. Allowing protected preemption and giving an
unresolved strong reference zero broke `resolveWith_iff`.
