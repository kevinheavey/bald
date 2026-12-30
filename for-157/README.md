# What the GOT and PLT proofs wait for

This directory is for stream 157 (the Aeneas fork) and for whoever goes on with stream 146. It is not for `main`. Pin of the fork at the time: e9982048c5.

| Fault | Program | What Aeneas does | What waits |
| --- | --- | --- | --- |
| 1 | `context.rs`, `first` | It treats `context` on an option that holds a writable borrow as a function that hands the borrow back, but gives it the type of one that doesn't. The Lean code is ill-typed | `got::write_addresses`, proved on this branch |
| 2 | `capture.rs`, `twice` | "ADTs containing nested mutable borrows are not supported yet": a closure or structure keeps `&mut Image<'_>` | `write_x86_64` in bald-output-dyn-tables, `write_iplt` in bald-output-synthetic |
| 3 | `got-internal-error.rs` (a shortened `got.rs`), run by `got-internal-error.sh` | An internal error in `mk_aignored` | the loops of `got::write` |
| 4 | `map-places.rs`, `mutable` | "Key already registered": `map` on an option in a structure that also has writable borrows behind a shared one | the start of `got::write` |
| PE | `is_some_and.rs`, `store` | A closure in `is_some_and` that writes to a borrowed slice loses what it wrote. The Lean code is ill-typed | `apply_section`, on `claude/stream-146-fill` |

`got-internal-error.rs` and `got-loops.rs` replace `crates/bald-output-content-tables/src/got.rs`. `got-loops.rs` has Bald's real loops and only a shorter start, and it translates: one loop for the test that every word fits
into the section, and in its end the loop that writes `first` and `second` of `Slots::stored`. Aeneas repeats both for each way to get there and splits the structures into some 50 parameters, so a
proof should wait for the translation of the real function.

`address_slots.lean` has the two definitions that were put into the translation by hand to check `GotAddresses.lean`: `context_mut`, and `address_slots`, which uses it. The proof was only checked against
this, and only with overflow checks. So it doesn't count as proved yet.
