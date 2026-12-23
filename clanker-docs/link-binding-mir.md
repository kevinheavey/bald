# Ordinary ELF binding from Rust MIR

[LinkBinding.run_exact](../verification/LinkBinding.lean) proves that
folding the [ordinary binding contract](../verification/LinkBindingMir.lean)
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

[The Aeneas check](../scripts/check-aeneas.sh) runs Charon on the
production [select](../crates/bald-resolve-binding/src/lib.rs) and the
implementations it calls in the input and resolution crates.
`-Zalways-encode-mir` retains the non-inline dependencies. Charon shares
tails using forward breaks. The fork resolves these before symbolic execution.

[LinkBinding.Extracted.ordinary](../verification/aeneas/LinkBindingRefines.lean)
proves equality between this function and the contract used by the
fold proof. Both sides return the collision payload and the entire global.
The theorem ranges over arbitrary old and incoming symbol identities, global
fields, both policy flags, extraction status and callback computations.
It preserves the opaque name pointer. The callbacks receive the old symbol
and displacement event on the specified paths, including when a callback
fails. The undefined case uses Rust's own strong-reference lookup.

The theorem starts with no UNIQUE history, an undefined, weak or strong
rank, an old section for a weak winner and an incoming GLOBAL or WEAK
binding. The surrounding proofs assume the Lean rules for archive extraction,
COMDAT elimination, reference demands, GC, cache validation and revision policy.
They do not establish how the Rust driver orders candidates, records undefined
references or chooses its write set. A separate
[proof](../verification/aeneas/ReferenceState.lean) covers any run of untyped
references: they change only the demand and the TLS record. COMMON, GNU UNIQUE history and
arbitrary DSO binding remain outside the ordinary projection.

## Reproduction

Run `scripts/check-aeneas.sh /path/to/aeneas` for the extraction and
the refinement proof, then `scripts/check-relr-proof.sh --images` for
the downstream proofs and real links.

The [Rust probe](../verification/link_binding_probe.rs) and
[Lean probe](../verification/LinkBindingProbe.lean) compare 192 combinations
of previous rank, binding, both policy flags, extraction, file demand and
load-order answer. They check the winner, rank, UNIQUE byte, callbacks
and collision payload. [Seven native mutations](../verification/link_binding.py)
must each produce a difference from the contract.
