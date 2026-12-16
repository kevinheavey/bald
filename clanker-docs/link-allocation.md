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

[The extractor](../verification/link_allocation_mir.py) reads the pinned
dev MIR for the allocator bodies, arithmetic helpers and the relevant
blocks of `lay_out`. It emits [Lean decisions](../verification/LinkAllocationMir.lean)
using the extracted search bound, minimum tail, comparisons, padding
operator and zero-size branch. Reviewed fingerprints guard the remaining
instructions. The model implements ordered-set iteration, insertion,
removal and the method handoffs explicitly. The correspondence relies on
rustc, the extractor, those reviewed translations and the BTreeSet and
iterator contracts.

Run `scripts/check-relr-proof.sh`. [The Rust probe](../verification/link_allocation_probe.rs)
compiles the production room and cursor sources in a temporary directory.
The extractor checks their MIR against the Cargo build. [Lean replay](../verification/LinkAllocationReplay.lean)
checked 9,838 successive requests across scenarios, including 3,816 room
hits, 1,334 cursor reservations and 4,688 refusals. It checks every returned
address and cursor boundary. Four mutations to the Rust search bound,
tail threshold, miss invalidation and cursor fit must change both the
translation and the native observations. Six additional MIR edits must fail
template review.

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
