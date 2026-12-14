# From a moved definition to the previous cache's users

An unchanged caller can still need repair when a definition moves. The
[reverse index](link-closure-mir.md) searches the tables it receives.
An earlier filter decides which tables are worth opening. This check
starts from the previous successful revision's actual cache and asks
whether that filter hides any user.

## Movement and narrowing

The [translator](../verification/link_prefilter_mir.py) reads Rust dev
MIR from four production crates. It checks the reviewed block shapes,
including operands, closure bodies and cleanup paths. It translates the
movement and filtering decisions into [Lean](../verification/LinkPrefilterMir.lean).
Ten edits must alter the translation and five others must fail review.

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
normalization, churn, the compiler, the Python translator and library
contracts remain external.

Run `python3 verification/link_prefilter_mir.py` to check the translation.
With Lean modules built, including `LinkPrefilter` and `LinkDiscovery`,
run `TMPDIR=/dev/shm python3 verification/link_prefilter.py` on an
executable Linux tmpfs supporting write leases. The combined
`scripts/check-relr-proof.sh --images` includes both checks.
