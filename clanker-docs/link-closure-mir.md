# Finding callers after a symbol moves

The incremental linker can leave a stale pointer in an unchanged object
when a definition moves in another file. The check asks which objects have
to be revisited given two resolutions and layouts.

## Indexed lookup

[Aeneas](aeneas.md) translates the production
`bald_elf_replace_index::matching` function, the key constructor and all three callbacks. Each 128-bit key
holds the hash in the upper 64 bits, then a 32-bit table number and a
32-bit row number. `key_fields` proves that decoding any constructed key
recovers all three values. A key with both ordinals zero supplies the
lower bound for its hash. The control checks follow serial appends and
the parallel split of a zero-filled vector through the final sort.
[The refinement proof](../verification/aeneas/LinkClosureRefines.lean)
assumes a successful `AsRef` and rows sorted by hash. It derives the
partition boundary and follows every call to `next` on the returned
iterator, including the final `None`. The results must equal the
[lookup contract](../verification/LinkClosureMir.lean), including
duplicates, order and both casts from `u32` to `usize`. This relies on
the compiler, Aeneas and its standard library models. The fork proves
its binary search model returns the boundary for a partitioned slice.

[LinkClosure.matching_eq](../verification/LinkClosure.lean) proves that
every equal-hash candidate is returned in order for any sorted index.
`indexed_hit` gives an exact spelling witness for each live use of a
requested name given complete index rows and a checked user list. This
allows even a constant hash function.

## Which fields can be skipped

Lean requests live named sites whose winner or target address changed.
At either end of a forwarding transition it also requests the retained
entry's name. It checks the association between sites and input objects
and compares the entire user list with an independent scan of definitions
and references, including losing definitions. The repair revisits these
users, changed files and owners of new or relocated sites.

* `retained` proves that each skipped site already occupied the same
  field with the same value. Selection needs no read of the old bytes.
* `closure_eq` proves that given a correct previous output and successful
  `LinkBindingRepair.patchMir`, the selective writes produce the same byte
  function as that repair, starting from the same old bytes.
* `physical_eq` covers validated direct and forwarded images, including
  the jump opcode and displacement. The selective writes equal
  `LinkRepair.repairs` on the same starting bytes and agree with the
  observed current image on every live physical field. This leaves
  unrelated padding in the observed image unconstrained.

## Checking the final set of whole objects

[LinkClosure.covered_repair](../verification/LinkCoverage.lean)
allows any final set of whole objects. A retry may have promoted an input
or satisfied a dependency without asking for every moved name. Check
each live site outside the set against the preceding source. It must have
existed, have the same physical field at the two resolved placements and
avoid every potentially redirected name. This check needs the two sources
and layouts. It never consults the old field contents.

Given a valid predecessor with the required direct fields and a valid
current image, selective writes under that condition equal full repair of
the same starting bytes and agree on all current physical fields. This
sufficiency test accepts redundant adoption. It says nothing about the
number or cost of retries. The ordinary replay checks candidate sets
including new and relocated sections. It also rejects every deletion
control that would have left a stale field.

[Selective repair from the planner](link-demand.md) derives this
coverage condition from the reader index, publication and adoption
contracts. The extended result handles SIZE and computes the new fields
without requiring a valid new image as a premise.

The [growing-table replay](link-rounds.md) uses the actual final whole
set from each observed adoption round, without adding any objects.

## Replay and scope

Run `scripts/check-relr-proof.sh` for the proof and MIR checks. Include
`--images` to replay the histories. With the compiled modules on
`LEAN_PATH` and the [history](link-history.md) still available, rerun
`python3 verification/link_closure.py --manifest "$work/links"`.

[Replay](../verification/LinkClosureReplay.lean) pairs adjacent successful
snapshots, including full links and transitions between fixtures. It runs
[production Tables::users](../verification/link_closure_probe.rs) twice
on the decoded object population and checks rejection of an incomplete
population. The default run covered 106 transitions, three forwarded
images, 64 nonempty movement queries with 199 users and 11,483 retained
fields. Each spurious index and single-user deletion was rejected. In 57
deletion tests the missed object would leave a stale current field.

With the [longer walk](link-history.md) covering all 512 ordered
triples, the check covered 555 transitions, 26 forwarded images and
394 movement queries with 1,187 users. It retained 45,969 fields. The
new coverage condition rejected all 341 deletion cases where omission
would have left stale bytes.

These are candidate repairs between observed endpoints. The probe records
every regular object and archive member by ordinal, including unselected
members. Replay checks user discovery on that population. The Rust cache
prefilter, generation of movement requests, repeated adoption rounds,
budget decisions and actual commit path remain outside the proof.
