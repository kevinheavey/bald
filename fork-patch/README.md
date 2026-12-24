Notes and proofs for the archive drain (stream 80). Not for `main`. The changes to Aeneas are on the branch
`claude/shared-joins-80` of kevinheavey/aeneas, on top of 3f1ae8db and b3e1d8cc.

With them the whole drain translates except its two ordered forms: `drain_with_threshold`, `settle`, `take_late_references` and
`serial_step` in bald-resolve-extract-drain, `append_rows` in bald-resolve-extract-symbols, and `admits` and
`claim_multi_names` in bald-resolve-extract-chosen. All files in `examples` translate except b2, g2, g8, h6, i4 and m1. In m1 the translation reads
`r[i]` twice and does not know that both reads give the same value.

`settle_in_scan_order` and `lld_order::settle` do not translate yet.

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

- Ended mutable loans (`AEndedMutLoan`): both sides must have the same given back value, so the loan ended before the switch.
- Ignored mutable loans (`match_aignored_mut_loan`): the children are matched, and the loan ids must agree with
  the other uses of the ids. Stream 79 has the same change on its own branch.
- What a finished mutable iterator leaves in the abstraction of a longer lifetime (`destructure_abs`): the projections
  stay, next to each other. Only if this abstraction owns no mutable borrow of the type.
- A shared borrow whose loan is in the same abstraction (`drop_self_borrows`): both end together, and the loan stays.
- Useless abstractions (`drop_useless_shared_borrows`): they hold only shared borrows and lend nothing. Their children
  become children of their parents. Only in the second attempt after a failed join. Without that condition
  `input-selection` no longer translated.
- Undone copies (`undo_shared_copies`): Aeneas gives new names to a copied value with shared borrows and to its copy. If only one
  of the two is still in use, it gets its former name back. All three names stand for the same value in the translation. Only
  in the second attempt.
- Shared borrows inside marked shared loans: a mark tells which side a borrow came from, and that matters only when
  ending it gives something back.
- Ending the borrows of a shared loan to join it: ending a shared borrow is always allowed. If it is needed later,
  the translation fails there.
- `HashSet::insert`, `HashMap::entry` and `Entry::or_insert` in the library: models of the standard functions, like those next to them. A key keeps
  its place, and `or_insert` gives the value that is there or the new one (`HashMap.entry_or_insert.spec`).

The last commits, from "join nested shared borrows, structures and regions in more loops" on:

- Nested shared borrows in a join, and shared projections of a value that was given back in part: nothing can be updated through them, so
  the value stays the same.
- A pair of a shared loan and its only borrows in one abstraction (`close_shared_pairs`): they end together.
- Regions that are one region on one side of a match (`unify_regions_like`), and abstractions that are merged on one side
  (`flatten_like_source`): merging regions only makes the borrow check stricter. If the match then fails, so does the translation.
- A structure that is expanded on one side (`expand_like_source`): naming the fields of an unknown value is always allowed.
- Shared borrows of the same loan in one abstraction count once: they end together.
- Values that must stay fixed in a loop are compared without the numbers of their shared borrows. Each join gives
  new numbers, and they only keep the borrows apart.
- The values of an abstraction match in any order: the order comes from their numbers and has no meaning.
- The search for the fixed point of a loop may take 6 passes instead of 2. The result is checked as before.

Checks on 2026-12-24:

- The fork's extraction tests: apart from the line number of one expected error, no output changed. IteratorLast.lean differs from the file in
  the fork, but the pin gives the same output here. multi-target and target-features did not run, because a macOS target
  was missing. Lean accepts the output of the new test nested_shared_joins; the other outputs were not compiled.
- All 275 entries of Bald's catalogs gave the same Lean code as with 68fef15d. That was with every change except the last
  four commits. The extraction tests above ran with the first six commits only.

`proof/AppendRows.lean` proves that `append_rows` adds to the queue what `Appended` in DrainRun says. It needs one
translation with the roots of `resolve-extract-worklist` and `append_rows`, made through bald-resolve-extract-pipeline.
`proof/translate.py` shows the settings (its paths are those of one session). The ten proof modules up to DrainRun
compile against that translation if the namespace is renamed. It assumes that:

- the rows are the strong references of the file, in order, and none is a COMMON symbol (`Reads`);
- `group_shadow` never says yes, so no file of a group defines a name after its first provider;
- `note_defined` reports no contested name (`Quiet`). It reports through an atomic, which the translation does not show.

`proof/ServeStep.lean` proves what `serial_step` does with one entry of the queue, for a plain reference and without the lists of
the ordered walks (`step_exact`): it drops the entry if `wanted` gives no member. If `admits` refuses the member, only the claims
change. Otherwise it sets the flag of the member, claims and raises its names, and adds to the queue what
`append_rows` adds. The translation has one table for the whole step, but `raise_definitions`
changes the table through atomics. `Takes` therefore has a second table, `later`, for the calls after it. `step_exact` gives it with the
same table twice, and DrainStep uses it with the later one.

`proof/ClaimStep.lean` proves what `admits` answers and records (`admits_exact`), and what claiming one name does (`claim_exact`).
It covers the reports of contested names that go through `&mut`, not those of `contest`, which
go through an atomic. `proof/ClaimRows.lean` proves what `claim_multi_names` records for all rows of a member (`claims_exact`).

`proof/DrainStep.lean` joins these with the model `Drain` in DrainRun. An entry that `admits` refuses is the case `refuse`
(`refuse_exact`), and a member that `serial_step` loads is the case `load` (`load_exact`). It assumes, besides the assumptions above:

- the table and the flags are right before the step and after it (`At`);
- the member has the rows of the file (`Names`, `Reads`);
- the member that the table itself has for a name is the first one in the command (`Leads`);
- `note_lld_pick` and `extraction_cause` change no provider and report nothing (`Neutral`);
- two names never share an entry (`Distinct`), and the link needs no archive that GNU ld has passed for good.

`proof/SettleRun.lean` proves that the loop of `settle` serves the queue in order to its end, or until a restart is asked for
(`loop_exact`). `proof/LateRefs.lean` proves what `take_late_references` splits off. `proof/LateLoop.lean` joins them for
`drain_with_threshold` (`drain_exact`). `proof/DrainLoop.lean` and `proof/LoadedMembers.lean` show that such a run is a run of `Drain`, and
that **the members it marks are those that the reference linker loads** (`loaded_exact`). These assume besides:

- `speculate` reaches a state that the serial steps reach too (`Same`). This is not proved;
- no COMMON symbol waits for a definition, and the drain has neither GNU ld's order of visits nor LLD's (`Visits`);
- the run contests no name (`Calm`, `Waits`), so it asks for no restart;
- raising the names of a member puts them in the table (`World.raises`). The translation has the same table before and after, since
  the names are raised through atomics. The steps therefore say which table each of them sees. For the translated loop it is always the same one,
  and `loaded_exact` is for the tables that Rust has. The two are not joined by a proof.

Not proved yet: `speculate`, COMMON symbols, a name in two members of one archive, the two ordered drains, how the table and the queue
are built (`Built`, `Seated`, `Rest`), and the files that the drain gets.

They also need PartialLoop from `verification/aeneas`, and `appends_exact` and `appended_exact` in DrainRun without `private`.

None of these proofs uses axioms other than propext, Classical.choice and Quot.sound.
