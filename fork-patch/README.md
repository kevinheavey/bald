Changes to the Aeneas fork for the archive drain (stream 80), on top of 68fef15d. Not for `main`: they belong
in kevinheavey/aeneas. Apply them there with `git am`.

With them `append_rows` in bald-resolve-extract-symbols translates as it ships. All files in `examples`
translate except b2, g2, g8, h2 and i4.

Why each change keeps the translation sound. These are arguments, not proofs. In all of them, a borrow
matters to the translation only if ending it gives a value back, which only mutable borrows do. A shared borrow is a copy of the
value, taken when it was made. Aeneas uses shared loans only to check that nobody writes to the value meanwhile,
and rustc has checked that already.

- Dropped shared projections (`drop_shared_projections`): only for types without a mutable borrow. No value depends on them.
  What is lost is that Aeneas no longer sees that such a loan is in use. It may end the loan earlier, and
  the copies that exist keep their value.
- Hoisted shared loans (`destructure_abs`): the loans stay in the same abstraction, next to the outer one instead of below it.
  Only for types without a mutable borrow, since a mutable loan below another one would give back into it.
- Matched temporaries that end in every branch (`end_temporaries`): only unnamed locals that are never borrowed, hold no mutable
  borrow, and have no use after the switch. Their value is not read again.
- The second attempt after a failed join (`eval_switch`, `prepare_match_ctx_with_target`): it ends abstractions that
  have no loan left, which Aeneas may do at any time. With `end_shared` it also ends one that borrows from
  an abstraction that stays, if all those borrows are shared. It runs only if the first attempt failed. With this change applied
  always, `gc-closure` and `input-parse` no longer translated.
- Phantom lifetimes of closures: they occur in no field and no constraint of the closure.
- Symbolic shared loans without a borrow after a join: only marked ones without a mutable borrow. Before, a mark that
  stayed was always an internal error.

Checks on 2026-12-24:

- The fork's extraction tests: apart from the line number of one expected error, no output changed. IteratorLast.lean differs from the file in
  the fork, but the pin gives the same output here. multi-target and target-features did not run, because a macOS target
  was missing. Lean accepts the output of the new test nested_shared_joins; the other outputs were not compiled.
- All 273 entries of Bald's catalogs gave the same Lean code as with 68fef15d. That was before the last change to the
  source, for which the comparison is being repeated.

`proof/AppendRows.lean` proves that `append_rows` adds to the queue what `Appended` in DrainRun says. It needs one
translation with the roots of `resolve-extract-worklist` and `append_rows`, made through bald-resolve-extract-pipeline.
`proof/translate.py` shows the settings (its paths are those of one session). The ten proof modules up to DrainRun
compile against that translation if the namespace is renamed. It assumes that:

- the rows are the strong references of the file, in order, and none is a COMMON symbol (`Reads`);
- `group_shadow` never says yes, so no file of a group defines a name after its first provider;
- `note_defined` reports no contested name (`Quiet`). It reports through an atomic, which the translation does not show.
