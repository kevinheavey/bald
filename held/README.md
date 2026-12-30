Drafts for the proofs of the writers of i386 jumps and local pointers. Not for main.

They wait for stream 157 (the Aeneas fork): `get_mut(..).context(..)?` and associated constants with a lifetime.

- `*.lean` here are finished proofs, with examples, of a version of the Rust that has the loops in functions of their own (`jumps.rs`, `pointers.rs`, `lib.rs`, `local-lib.rs`).
  That version must not land: Bald isn't rewritten for proofs.
- `new/` and `verification/aeneas/ImageJumps.lean` are for `write_imports` as it is. `loop_jumps` there is general, so it doesn't name the fields of `Prepared`.

## `fork/borrowed-params.patch`

A finished fix for the Aeneas fork, not merged yet. Apply it with `git am` on `lean-fixes` at e998204. `fork/borrowed_params.rs` is its test, which the patch also has.

- **Problem:** `file.get_mut(at).context(..)?` takes `T` of `context` as `&mut U`. The caller expects a function that says what the borrow contains in the end, and the translation of
  `context` has none. Lean said "expected a product type". It is what `write_imports` and `LocalImports::write` wait for.
- **Fix** (`src/BorrowedParams.ml`): the call gets a copy of the function where `T` stands for `&'a mut T`, with `'a` as one more lifetime. The other calls keep the original.
- **Why it keeps the meaning:** the copy is an instance of the function, with the same body and the same argument, and the interpreter derives the new result from that body. If there is no
  body, the copy is one more unknown function. It assumes nothing about the original, so proofs need a model of the copy too, such as `context_borrowed0` for `anyhow`.
- **Left out:** functions of which the library has a model, parameters with a trait bound, functions used as values, and borrows deeper inside of `T`, such as `(usize, &mut U)`.
- **Tested** on 2026-12-30:
  - Lean accepts the test program and rejected it before. 300 random inputs gave the results of the Rust code.
  - The other test programs of the fork give the same Lean as before (312; two that need another target are left out).
  - `random_borrows.py`, which now calls such functions too, with seeds from 71400 on for about 50 minutes: 954 functions gave the results of Rust, 97 were rejected, none differed.
  - In `write_imports` of Bald the error is gone.
- **Next:** take it into `lean-fixes`, add the paragraph above to "Why changes to the fork keep the meaning" in `clanker-docs/aeneas.md`, move the pin, then prove the two writers.
