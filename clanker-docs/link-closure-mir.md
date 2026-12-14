# Finding callers after a symbol moves

The incremental linker can leave a stale pointer in an unchanged object
when a definition moves in another file. The check asks which objects have
to be revisited given two resolutions and layouts.

## Indexed lookup

[The translator](../verification/link_closure_mir.py) extracts
`bald_elf_replace_index::matching` and its three callbacks from Rust MIR.
[The generated Lean function](../verification/LinkClosureMir.lean) uses
the contract of `partition_point` on sorted rows, then models the run of
matching hashes and projection to table and global symbol ordinals.
The translation assumes standard iterator and slice semantics and lossless
casts from `u32` to `usize` on the target. The compiler and translator
are trusted. Six mutations exercise both comparisons, projection order,
the suffix offset, the iterator operation and the captured hash.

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

These are candidate repairs between observed endpoints. The probe records
every regular object and archive member by ordinal, including unselected
members. Replay checks user discovery on that population. The Rust cache
prefilter, generation of movement requests, repeated adoption rounds,
budget decisions and actual commit path remain outside the proof.
