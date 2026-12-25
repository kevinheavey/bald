# Choosing an unpinned replacement address

An available room can go unused. The replacement planner searches the
first 64 size-eligible rooms of each allowed kind. Alignment can rule out
all 64 and leave the 65th usable. The [allocator proof](../verification/LinkAllocation.lean)
preserves this distinction when explaining a decline.

## Production branch

In [lay_out](../crates/bald-elf-replace-plan/src/lib.rs), a section that
reaches the ordinary unpinned path already has a chosen patch segment and
an ordered list of room kinds. The planner skips old rooms when the
section has size zero or needs file bytes for zeroed data. Otherwise
[Own::take](../crates/bald-elf-replace-spans/src/lib.rs) tries each kind,
ordering rooms by size and then start. An unsuccessful search falls back
to [Cursor::take](../crates/bald-elf-replace-spans/src/cursor.rs) in the
unused part of the patch segment.

* `choice` proves that a reuse hit takes the first feasible candidate in
  that bounded, ordered sequence. The placement starts at the least aligned
  address in the room. Its tail begins at the end of the allocation and
  ends at the old exclusive end. Only tails of at least 16 bytes return
  to the free set. The minimum-room shortcut gives the same answer as
  the bounded search.
* `give_ready` and `attempt_ready` preserve representable exclusive ends
  and the correctness of cached misses. Adding a room below the requested
  size leaves the eligible sequence unchanged. Adding an eligible room
  clears the miss. A removal also clears it. Even removing a room
  ineligible for reuse due to alignment can change the scan window.
* `padding_first`, `mask_down` and `aligned_exact` handle both power-of-two
  and general alignment. They check the wrapping negation and low-bit
  mask, checked addition and 64-bit complement mask, and the non-power-of-two
  remainder paths. Zero alignment means one. The two implementations
  agree on the first aligned address whenever it is representable.
* `cursor_safe` proves that success reserves the aligned bytes without
  crossing the segment end. `refusal` proves that the combined decision
  declines exactly when no searched room fits and no aligned reservation
  fits the cursor. A decline preserves the cursor. It may record a miss.

## Rust correspondence and replay

Run `scripts/check-aeneas.sh PATH_TO_BUILT_FORK`. Aeneas translates
the production room constructor, placement, cursor reservation and
arithmetic helpers. [Lean](../verification/aeneas/LinkAllocationRefines.lean)
relates the results to [the allocator contract](../verification/LinkAllocationMir.lean)
for arbitrary 64-bit arguments. Placement assumes a representable room
end. The cursor must start at or below its end. The proof checks rejection
and the resulting cursor and ignores diagnostic text.

Run `scripts/check-spans-aeneas.sh PATH_TO_BUILT_FORK` to check the same
Rust crate with and without overflow checks. It includes the following
proofs that replace the six room and seven cursor harnesses.

* [Room cuts](../verification/aeneas/SpanRooms.lean) preserve the exclusive
  end. A second cut starts at or after the end of the first allocation.
  Every nonzero alignment uses full-width division or masking.
* [Cursor creation and append](../verification/aeneas/SpanFront.lean)
  distinguish both opening errors. Every request uses the first available
  multiple or preserves both cursor fields if no placement fits.
* [Suffix reservation](../verification/aeneas/SpanSuffix.lean) rounds down
  after subtracting the size. The [last aligned start](../verification/aeneas/SpanShape.lean)
  exists exactly when an aligned request fits. X139 chooses RELRO when
  present. Otherwise it chooses data. [The next allocation](../verification/aeneas/SpanTemplate.lean)
  uses the returned prefix with the new exclusive end. The template
  alignment must be a power of two, and the minimum alignment is eight.

[Eight edits](../scripts/spans-aeneas-mutations.tsv) run on temporary copies
of the production source. Each must produce the recorded wrong result
before the corresponding proof fails. [Rust tests](../crates/bald-elf-replace-spans/tests/cursor.rs)
also check exact fit, refusal, retry, and a zero-only image.

[OwnRooms](../verification/aeneas/OwnRooms.lean) follows the shipped set of free rooms itself. A section gets aligned bytes
inside of one room, and all that is left stays apart from them. [The places of a patch](link-cache.md#what-a-patch-leaves-that-moves-or-adds-sections)
shows how this and the proofs about pinned sections give every section bytes of its own.

[RoomChoice](../verification/aeneas/RoomChoice.lean) proves that the shipped code makes this choice. `give_exact` and
`take_exact` show that the set of rooms of one kind and its remembered miss change exactly as `give` and `take` of the
allocator proof do, so `choice` and `refusal` hold for them. `put_back` shows that an old place joins only the rooms of
its kind, `asked_in_turn` that the kinds are asked in order until one has room, and `settle_exact` that a section
without bytes, or for which no kind has room, goes to the cursor. [PlaceKinds](../verification/aeneas/PlaceKinds.lean)
says which kinds a section may ask: only a section that the loader zeroes asks for a zeroed place, and a `.bss` with
bytes in the file asks for none. Ten edits of the Rust code must each change a result and break one of these theorems,
such as other bounds of the miss, the tail and the search. The proofs use the translator's model of an ordered set.

Run `scripts/check-relr-proof.sh --images` for the [Rust probe](../verification/link_allocation_probe.rs)
and [Lean replay](../verification/LinkAllocationReplay.lean). Across 9,838
requests they agree on 3,816 room hits, 1,334 cursor reservations and
4,688 refusals. They check every returned address and cursor boundary.
The replay must reject Rust changes to the search bound, tail threshold,
miss invalidation and cursor fit.

The [growing table prediction](link-rooms.md) also reconstructs the
first writable segment and the later cursors for a single edited owner.
It checks all six nonempty requests, including the attempts before retries.

The general proof begins with the supplied rooms in BTreeSet order and a valid
segment cursor. It assumes the chosen kinds, segment and room ownership
are appropriate and the free intervals do not overlap unrelated data.
Pinned and folded sections, segment construction, thunk emission and later
planner vetoes have separate conditions. The [placement audit](link-placement.md)
checks the cache and file after successful links. It does not infer the
original search inputs or intermediate allocator decisions from the file.
