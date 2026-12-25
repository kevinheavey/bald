# Assigning versions and reading back the emitted words

[The Rust layout pass](../crates/bald-layout-dyn-strings/src/versions.rs)
shares a 15-bit index space between version definitions and imports.
Zero is local, one is global and named definitions start at two. The
first requirement starts immediately after the named definitions. A
provider identity and the exact version name bytes form one key.

## What Lean establishes

[DynLayout.lean](../verification/DynLayout.lean) treats the interning
map and the corresponding per-provider flags as one state. For an
arbitrary finite stream of demands it proves the following properties.

* `preflight` relates any duplicate-free enumeration of the unique
  keys, as counted before the loop, to the final allocation cursor.
  The two counts agree regardless of set enumeration order.
* `indices`, `first_use` and `never_renumber` give dense, unique indices
  in first-use order. `bounds` proves separation from every definition
  and the hidden bit when the final cursor is at most 32768.
* `requirements` establishes both membership and the flag value for
  every key. An auxiliary is weak exactly when all its demands are weak.
  In LLD mode a reference is weak if it lacks a strong use. GNU mode
  issues strong demands.
* An explicit match takes precedence over script selection. A nondefault
  match sets the high bit, including 0x8001 for a hidden global. A missing
  match falls back to the chosen script node or the global index.

[DynLayoutWriter.lean](../verification/DynLayoutWriter.lean) feeds the
ordered assignment stream into the [version writer](dyn-writer.md).
`readback` reopens its stores on any prior file. It covers the null
slot, suppressed section, local symbols, definition ordinals, imports
and standalone demands. `imported` identifies the precise final
requirement for the word at an arbitrary symbol ordinal, including
promotion by a later strong use. `bare` proves that a standalone
requirement forces a mandatory record without adding a symbol slot.

## Connection to production

The theorems about the Rust itself are [ListedNeeds](../verification/aeneas/ListedNeeds.lean) for the versions of libraries
and [OwnVersions](../verification/aeneas/OwnVersions.lean) for the file's own ([details](aeneas.md)).
They replace a control proof that compared the compiled code with the model above. The model remains because
[DynSelect.lean](../verification/DynSelect.lean) builds on it.

The Rust probes in `versions.rs` check GNU and LLD assignment and 4,096 histories of requests, including
every prefix. Among other things they check that a record stays weak while all its uses are, which the theorems leave open.
Run the [focused suite](dyn-group.md) for the native probes.

[SymbolVersions](../verification/aeneas/SymbolVersions.lean) is about all of `build_requirements`: each symbol comes with the version
that its own library gives it. [DefinedVersions](../verification/aeneas/DefinedVersions.lean) is about all of `build_definitions`: the nodes of the script
and the symbols that `.symver` binds lead to records with the right names. Not proved: which own versions are weak.
