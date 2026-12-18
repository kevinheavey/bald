# From a moved definition to the previous cache's users

An unchanged caller can still need repair when a definition moves. The
[reverse index](link-closure-mir.md) searches the tables it receives.
An earlier filter decides which tables are worth opening. This check
starts from the previous successful revision's actual cache and asks
whether that filter hides any user.

## Movement and narrowing

[Aeneas](../scripts/check-aeneas.sh) translates production
`Pinned::publish`. [Lean](../verification/aeneas/LinkPrefilterRefines.lean)
proves the address and optional retirement pair for arbitrary pins,
new placements and flags. The proof requires the alias lookup to return
its result only when the original pin is missing.
[Control checks](../verification/aeneas/control/Selection.lean) cover
the surrounding archive and cache predicates and the movement request.
They compare normal branches with [the contract](../verification/LinkPrefilterMir.lean)
and reject swapped successors. Changes to the emitted programs, including
call arguments, also require review.

* [Pinned::publish](../crates/bald-elf-replace-copies/src/entry.rs)
  either retains an existing non-TLS pin or retires the old address.
  A shared pin retires with zero usable room. An alias may supply an
  entry when the name itself has no pin.
* [lay_out](../crates/bald-elf-replace-plan/src/lib.rs) pushes the
  name of a retirement into the movement plan. The
  [check_moves closure](../crates/bald-elf-replace/src/lib.rs) requests
  just the names the caller has yet to mark movable.
  [outstanding](../verification/LinkPrefilter.lean) proves that if a
  pinned public address changes, the request contains that name unless
  it was already marked movable. This holds with arbitrary surrounding
  rows. `settled` characterizes the absence of a request.
* [Shelf::holding](../crates/bald-elf-replace-inputs/src/lib.rs)
  considers an empty metadata table, a hit on length and both name
  hashes, or a replacement object. For an archive with member records
  it uses the union of the members' decisions. `candidate` and
  `keep_exact` give the conditions under which a table survives. Name
  hashes may collide. A subsequent exact spelling test decides usage.

[complete](../verification/LinkPrefilter.lean) proves that narrowing
preserves the entire ordered user list required by `LinkClosure.check`
when coverage passes and the requested names match the independent
closure. `retained` permits extra requests, including ones left from
earlier rounds. If every necessary name is planned or already handled
and the filtered tables cover the relevant uses, every site skipped
by the resulting adoption policy has its previous encoding.

## Native replay

The [probe](../verification/link_prefilter_probe.rs) has both the
production ELF entry point and a verification mode. It builds the
[static histories](link-history.md) in a private directory and then
opens its own saved generations through the production cache reader.
This keeps the cache's executable identity check intact. It also checks
36 pinned-entry decisions against Lean, varying pin, alias, sharing,
movement and fresh-template status.

For each pair of adjacent successes the [replay](../verification/LinkPrefilterReplay.lean)
derives the necessary keys from the two resolutions and placements. It
queries the old snapshot with those keys. The native probe compares
`Shelf::holding` followed by `Tables::users` with the same lookup across
all tables. Lean checks both the filtered table sequence and resulting
users against the old selected objects. It reuses those answers for
objects with equal paths and identical bytes. Changed or previously
unrecorded objects are scanned directly. Lean checks the merged user
list against the new population in its original order.

The default run covered 106 predecessor queries, five involving
archives. Filtering removed 281 tables and the cache contained 75
placed entries across these queries. The prior answers supplied 104
unchanged users. Removing individual users' coverage triggered 199
rejections.

These queries test candidate movements at observed endpoints. The
probe reopens a stable snapshot with no pending edits. The histories
include transitions between fixtures. They do not record an internal
movement plan from the original invocation. The proof still requires
coverage for promotions, forwarding, unpinning and any other movement
sources outside the retirement path. Cache creation, special path
normalization, churn, the Rust and Aeneas toolchains and library
contracts remain external.

Run `scripts/check-aeneas.sh PATH_TO_BUILT_FORK` for the Rust correspondence.
With Lean modules built, including `LinkPrefilter` and `LinkDiscovery`,
run `TMPDIR=/dev/shm python3 verification/link_prefilter.py` on an
executable Linux tmpfs supporting write leases. The combined
`scripts/check-relr-proof.sh --images` runs the replay.
