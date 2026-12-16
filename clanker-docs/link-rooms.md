# Observing section allocation during a link

The [allocator proof](link-allocation.md) starts with a request and the
available space. The [instrumented build](../verification/link_rooms.py)
gets both from the executing Rust planner. At the unpinned branch of
`lay_out`, one observation covers the actual `Own::take` and, on a miss
or bypass, `Cursor::take`. It records the result before propagating errors.

For each call, the observation includes the requested size, alignment and
zero-fill decision, cursor limits before and after the call, which allocator
supplied the result, and the returned address or refusal. A test accessor
reads every requested kind in order. It returns the ordered free rooms and
cached miss for each, both before and after the search. Bypassed requests
leave the lazy free set unevaluated.

[Lean replay](../verification/LinkRoomsReplay.lean) checks representable
endpoints, room ordering, kind identities and uniqueness, and validates
the cached misses by repeating the bounded search. It executes the
[allocation model](../verification/LinkAllocation.lean) on those pre-call
values. The recorded address, room hit flag, cursor and entire selected
bucket state must match.

* `LinkRooms.success` proves that an accepted hit selected the first
  fitting candidate at the least aligned address. An accepted cursor
  reservation follows a miss of every searched room, starts at the least
  aligned address and advances the cursor by exactly the padding and size.
* `LinkRooms.exact` relates both bucket states and the cursor to the
  allocation decision. Refusal means no allowed candidate fits and no
  aligned cursor reservation is possible. The cursor remains unchanged.

Run `scripts/check-relr-proof.sh --images`. The default histories produced
135 decisions. With the additional growing fixture the check covered 159
decisions, including 10 room hits and 149 cursor reservations. Of the
reservations, 123 were for zero-size sections. Replay requires both a room
hit and a positive-size cursor reservation. For every event it rejects a
flipped hit flag, changed address outcome, altered cursor and extra bucket.
There were no refusals in these histories. The separate allocator probe
exercises those.

## From cursor to published bytes

For the [growing table](link-rounds.md), replay also reads each published
ELF. The first reservation starts at the base of the new writable
`.bald.data` section. Its file offset and virtual address must agree with
a single read-write PT_LOAD. The segment's file-backed end supplies the
limit. Both later placements require that same mapping and resume at
the **previous executable's section end**. This allows the checker to
derive both cursor bounds without taking them from the trace.

`LinkRooms.published` proves that the symbol is at the first aligned
address from the resulting cursor, that the symbol end equals the new
section end and that the latter fits the segment. Replay rejects changes
to the symbol address, section end, segment limit and previous usage.
That comparison uses the last nonempty reservation for each edit.

## Predicting all the reservations for a growing table

[LinkGrowthReplay](../verification/LinkGrowthReplay.lean) reads the
previous ELF and cache plus the next command and input files before
opening the next executable. The changed object must contain one
nonempty allocated contribution. Its global pin spans the range, which
excludes the old room from both writable reuse buckets. The old size and
address must agree with the cache's physical owner, the symbol and all
the table bytes. The reader checks that every other input is unchanged.

The first move uses the full image's load ends, page alignment, section
sizes and trailing name reserve. This branch models retained unwind
tables and no dynamic tables. Subsequent moves obtain the writable
segment from the previous replacement state and cross-check its mapping,
capacity and used extent against the ELF. The request size and alignment
come from the edited object. `predicted` proves that every successful
prediction uses the first aligned address inside the derived bounds,
disjoint from the old table. `LinkGrowth.published` ties those bounds to
the decoded owner, cursor, address and payload length in the next image
and cache. Changing the address, size, state or predecessor fails replay.

Before opening the trace, Lean finds the two input files that name the
table, charges their sizes against the previous image's movement budget
and predicts the order of both reservations and the adoption round
between them. This covers the fixture's single reader and single edited
owner. Dropping or duplicating a reservation, moving the retry before
adoption or changing the requested name fails the comparison.
The initial layout formulas and pin classification are a specification
checked against these runs. Their full Rust implementations remain
outside the theorem.

## Remaining assumptions

The observation applies to each call even if later work abandons the plan.
It assumes faithful instrumentation and the supplied room ownership, kind
selection and segment limits. It does not track unrequested kinds, prove
disjointness of all supplied intervals or identify which attempts reach
publication in general. The separate [ownership replay](link-ownership.md)
checks pinned placements and shared executable ranges against previous
and published files.
