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
The check uses the last nonempty reservation for each edit. It relies on
the fixture having just one nonempty unpinned section and does not
predict the first segment's base before the first replacement.

## Remaining assumptions

The observation applies to each call even if later work abandons the plan.
It assumes faithful instrumentation and the supplied room ownership, kind
selection and segment limits. It does not track unrequested kinds, prove
disjointness of all supplied intervals, cover pinned placements or identify
which attempts reach publication in general.
