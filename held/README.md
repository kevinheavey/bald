Drafts for the proofs of the writers of i386 jumps and local pointers. Not for main.

They wait for stream 157 (the Aeneas fork): `get_mut(..).context(..)?` and associated constants with a lifetime.

- `*.lean` here are finished proofs, with examples, of a version of the Rust that has the loops in functions of their own (`jumps.rs`, `pointers.rs`, `lib.rs`, `local-lib.rs`).
  That version must not land: Bald isn't rewritten for proofs.
- `new/` and `verification/aeneas/ImageJumps.lean` are for `write_imports` as it is. `loop_jumps` there is general, so it doesn't name the fields of `Prepared`.

`fork/borrowed-params.patch` is a prototype for the Aeneas fork, on 92fc2af12b: it gives a call with a mutable borrow for `T` its own copy of the generic function.
`fork/e.rs` is the small program for it. It belongs on `lean-fixes` once stream 157 agrees.
