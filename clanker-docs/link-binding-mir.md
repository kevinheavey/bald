# Ordinary ELF binding from Rust MIR

[LinkBinding.run_exact](../verification/LinkBinding.lean) proves that
folding the [translated selection code](../verification/LinkBindingMir.lean)
over any ordered list of surviving definitions gives the first strong
definition, or the first weak one if there is no strong definition.
The fold carries the Rust rank, UNIQUE state, selected definition and
accumulated collision flag. It checks the rank and UNIQUE state before
each transition. A second strong definition keeps the earlier winner.
It raises the collision flag exactly when multiple definitions are
disallowed.

The input order is the effective load order for one name. Two weak
definitions trigger a query about which file loaded earlier. The Rust
transition can change the winner on a positive answer. In the ordered
fold the answer is always false. Both outcomes are tested. The
`effects` theorem also checks when a load-order query or displacement
callback occurs and the optional diagnostic payload. A successful
replacement reports a displaced weak section or a file-backed demand
on an undefined symbol. An undefined symbol with no file-backed demand
has no displacement event.

## Connection to repair

* `prefix_agreement` identifies the result with the first-weak and
  first-strong summary in [LinkResolveContract](../verification/LinkResolveContract.lean).
  `ordered_winner` connects it to the positional winner under an archive
  trace. `accepted_iff` combines the lifted strict collision check with
  the model's requirement that all strong references have winners.
* [LinkBindingRepair.step_eq](../verification/LinkBindingRepair.lean)
  substitutes the lifted binder for cache misses, cache updates and
  full resolution, and the [lifted relocation writer](link-repair-mir.md)
  for both patch and full construction. A zero-length initial image
  cannot retain any field, which gives the full writer. Equality with
  the Lean revision policy includes the selected route, all image bytes
  and the next cache. It holds for arbitrary placements, old images
  and stale or contradictory cache rows.
* `all_revisions` lifts this equality to every finite history.
  `targets` connects successful revisions to the selected definition at
  each active call and pointer covered by the [target theorem](link-resolve.md).
  [LinkHistoryAudit](../verification/LinkHistoryAudit.lean) runs this composed step on
  the reconstructed layouts. For a forwarded publication the step builds
  the logical direct image. The separate forwarding certificate checks
  the physical entry, references and jump.

## What crosses the language boundary

[The generator](../verification/link_binding_mir.py) obtains fresh text
MIR for the production [select](../crates/bald-resolve-binding/src/lib.rs)
from the pinned Rust compiler. It walks normal control flow specialized
to the previous rank (undefined, weak or strong), the incoming binding
(GLOBAL or WEAK) and absent UNIQUE history. It keeps both policy bits,
the extraction flag, the load-order answer and the presence of a
file-backed demand symbolic. Equal branches
collapse. The definition's identity is opaque. The only supported write
to that field is the incoming section symbol. The generator follows
the rank and UNIQUE stores, checks the callback arguments and rejects
unrecognized instructions on the explored paths.

This projection assumes the previous definition is either WeakUndef
or an ordinary section matching its rank. It relies on the translator,
rustc's text MIR and compiler, enum tags, constant values, scalar and
library semantics, and normally returning callbacks that leave the
global unchanged. The native probe checks the constants, initial state
and observable callback arguments. The proof uses the Lean rules for
archive extraction, COMDAT elimination, reference demands, GC, cache
validation and revision policy. It does not establish how the Rust driver
orders candidates, records undefined references or chooses its write set.
The separate [Kani harness](../crates/bald-resolve-binding/src/binding_proofs.rs)
also exercises undefined references. Neither proof covers COMMON,
GNU UNIQUE history or arbitrary DSO binding.

## Reproduction

Run `scripts/check-relr-proof.sh --images` for the proofs, generation checks
and real links. To check just the translation and differential controls
with the pinned Rust compiler and Lean 4.12, run

```sh
python3 verification/link_binding_mir.py --check
```

The [Rust probe](../verification/link_binding_probe.rs) runs 192 combinations
of previous rank, binding, both policy flags, extraction, file demand and
load-order answer with distinct old and incoming symbol IDs. It checks the resulting
winner, rank, UNIQUE byte, callbacks and collision payload against Lean.
The same comparison runs on seven changed Rust implementations and
their individual translations, for 1,536 transitions total. Each mutation
must change an observation. Five unsupported MIR edits must stop
translation. After a deliberate change, `--write` regenerates the module
for review and proof.
