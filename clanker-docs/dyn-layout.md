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

[The translator](../verification/dyn_layout.py) reads Rust 1.100.0
MIR. It extracts constants and branches from version assignment,
including interning, the strong-reference test and index validation.
It fingerprints the reviewed blocks and checks the resulting
[Lean projection](../verification/DynLayoutMir.lean) against the
checkout. The checker also guards the RELR provider sort and deduplication,
GNU truncation to the first provider, and strong bare requirements.
LLD keeps all eligible providers. Lean takes the selected demands as
input. Twelve modified MIR inputs must be rejected. The Rust probes
in `versions.rs` check actual GNU and LLD assignment and 4,096
interning histories, including every prefix. Run the
[focused suite](dyn-group.md) to reproduce both checks.

The proof starts after provider filtering and script matching. It
assumes valid node ordinals, the provider choices, demand order, the
presence of a base definition and supplied symbol strengths. The
translation, map and vector operations, allocation and compiler are
trusted. Fingerprints detect changes in the surrounding Rust control
flow. They supply no semantics for unmodeled instructions.
