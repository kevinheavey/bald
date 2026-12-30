import WasmGcRoots
import PartialLoop

/-! The names that options ask to export. Bald queues the definition of each, unless the name needs none.
It refuses names that nothing defines, but for a few that can stay missing. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds bald_wasm_gc_roots
namespace WasmNames

abbrev Ref := Std.Usize × Std.Usize

/-- **What the lookup owes.** `quiet` has the names that need no definition, and `find` gives the definition that a name leads to. -/
structure Answers {N : Type} (inst : names.Naming N) (quiet : Str → Prop) (find : Str → Option Ref) : Prop where
  settled : ∀ w n w', inst.settled w n = ok (true, w') → quiet n
  definition : ∀ w n o, inst.definition w n = ok o → o.map Prod.fst = find n

private theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

private theorem next_slice {T : Type} {it it' : core.slice.iter.Iter T} {o} (h : core.slice.iter.IteratorSliceIter.next it = ok (o, it')) :
    it.slice.val[it.i]? = o ∧ (o ≠ none → it' = ⟨it.slice, it.i+1⟩) := by
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · cases ok_inj h; exact ⟨List.getElem?_eq_getElem _, fun _ => rfl⟩
  next ge => cases ok_inj h; exact ⟨List.getElem?_eq_none (by simpa using ge), fun h => (h rfl).elim⟩

private theorem push_ok {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  simp only at h
  split at h
  · rw [← ok_inj h]; simp
  · simp at h

private theorem residual_err {residual} {r : core.result.Result Unit anyhow.Error}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame anyhow.Error) residual = ok r) :
    r ≠ .Ok () := by
  rintro rfl
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
  cases residual with
  | Ok never => cases never
  | Err => simp at h

variable {N : Type} {inst : names.Naming N} {quiet : Str → Prop} {find : Str → Option Ref}

/-- **If all names can be exported, their definitions are queued,** and nothing else is. -/
theorem names_exact (a : Answers inst quiet find) {w w' : N} {asked : Slice String} {q q' : alloc.vec.Vec Ref}
    (run : names.export_names inst w asked q = ok (.Ok (), w', q')) : (∀ r ∈ q.val, r ∈ q'.val) ∧
      (∀ text ∈ asked.val, ∀ n, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref text = ok n → ¬quiet n → ∀ r, find n = some r → r ∈ q'.val) ∧
      ∀ r ∈ q'.val, r ∈ q.val ∨ ∃ text ∈ asked.val, ∃ n, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref text = ok n ∧ find n = some r := by
  unfold names.export_names at run
  obtain ⟨it, hi, run⟩ := PartialLoop.bound run
  cases ok_inj hi
  unfold names.export_names_loop at run
  let K (i : Nat) (p : List Ref) : Prop := (∀ r ∈ q.val, r ∈ p) ∧
    (∀ j text, j < i → asked.val[j]? = some text → ∀ n, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref text = ok n → ¬quiet n → ∀ r, find n = some r → r ∈ p) ∧
    ∀ r ∈ p, r ∈ q.val ∨ ∃ text ∈ asked.val, ∃ n, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref text = ok n ∧ find n = some r
  refine PartialLoop.returns (fun x : core.slice.iter.Iter String × N × alloc.vec.Vec Ref => x.1.slice.val = asked.val ∧ K x.1.i x.2.2.val)
    (fun y : core.result.Result Unit anyhow.Error × N × alloc.vec.Vec Ref => y.1 = .Ok () → (∀ r ∈ q.val, r ∈ y.2.2.val) ∧
      (∀ text ∈ asked.val, ∀ n, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref text = ok n → ¬quiet n → ∀ r, find n = some r → r ∈ y.2.2.val) ∧
      ∀ r ∈ y.2.2.val, r ∈ q.val ∨ ∃ text ∈ asked.val, ∃ n, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref text = ok n ∧ find n = some r) ?_
    ⟨rfl, fun _ h => h, fun _ _ lt => (Nat.not_lt_zero _ lt).elim, fun _ h => .inl h⟩ run rfl
  rintro ⟨it, w1, q1⟩ x ⟨same, keep, past, only_⟩ step
  dsimp only at same keep past only_ step
  unfold names.export_names_loop.body at step
  obtain ⟨⟨o, it1⟩, hn, step⟩ := PartialLoop.bound step
  obtain ⟨at_, next⟩ := next_slice hn
  rw [same] at at_
  cases o with
  | none =>
    cases ok_inj step
    refine fun _ => ⟨keep, fun text mem => ?_, only_⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem mem
    exact past j text (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).1 (List.getElem?_eq_none_iff.mp at_)) hj
  | some text =>
  cases next (by simp)
  simp only [uncurry] at step
  obtain ⟨n, hs, step⟩ := PartialLoop.bound step
  -- The queue after this name.
  have finish : ∀ p : List Ref, (∀ r ∈ q1.val, r ∈ p) → (¬quiet n → ∀ r, find n = some r → r ∈ p) → (∀ r ∈ p, r ∈ q1.val ∨ find n = some r) → K (it.i+1) p := by
    intro p up now less
    refine ⟨fun r h => up r (keep r h), fun j text' lt hj n' hn' loud r hr => ?_, fun r h => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
      · exact up r (past j text' lt hj n' hn' loud r hr)
      · cases Option.some.inj (hj.symm.trans at_)
        cases ok_inj (hn'.symm.trans hs)
        exact now loud r hr
    · exact (less r h).elim (only_ r) fun e => .inr ⟨text, List.mem_of_getElem? at_, n, hs, e⟩
  obtain ⟨⟨b, w2⟩, ht, step⟩ := PartialLoop.bound step
  cases b with
  | true =>
    cases ok_inj step
    exact ⟨same, finish _ (fun _ h => h) (fun loud => (loud (a.settled _ _ _ ht)).elim) fun _ h => .inl h⟩
  | false =>
  obtain ⟨o1, hd, step⟩ := PartialLoop.bound step
  have found := a.definition _ _ _ hd
  cases o1 with
  | none =>
    obtain ⟨⟨r, w3⟩, _, step⟩ := PartialLoop.bound step
    obtain ⟨cf, hc, step⟩ := PartialLoop.bound step
    cases r with
    | Ok u =>
      cases ok_inj hc
      cases ok_inj step
      exact ⟨same, finish _ (fun _ h => h) (fun _ r e => by rw [← found] at e; cases e) fun _ h => .inl h⟩
    | Err e =>
      cases ok_inj hc
      obtain ⟨r1, hr, step⟩ := PartialLoop.bound step
      cases ok_inj step
      exact fun e => (residual_err hr e).elim
  | some p =>
    obtain ⟨r, text'⟩ := p
    obtain ⟨⟨r1, w3⟩, _, step⟩ := PartialLoop.bound step
    obtain ⟨cf, hc, step⟩ := PartialLoop.bound step
    cases r1 with
    | Ok u =>
      cases ok_inj hc
      obtain ⟨q2, hq, step⟩ := PartialLoop.bound step
      cases ok_inj step
      have hq := push_ok hq
      refine ⟨same, finish _ (fun r h => by rw [hq]; exact List.mem_append_left _ h) (fun _ r' e => ?_) fun r' h => ?_⟩
      · rw [← found] at e
        cases e
        rw [hq]; simp
      · rw [hq, List.mem_append, List.mem_singleton] at h
        exact h.imp id fun e => by rw [e]; exact found.symm
    | Err e =>
      cases ok_inj hc
      obtain ⟨r2, hr, step⟩ := PartialLoop.bound step
      cases ok_inj step
      exact fun e => (residual_err hr e).elim

/-- **What a missing name is held to.** `failed` says that the state has an error, which ends the link later. `who` asks for a name, `weak` has the
names with only weak references, and options are `lenient` if they don't want exports to exist. -/
structure Holds {N : Type} (inst : names.Naming N) (optional : Prop) (shared : Str → Prop) (who : Str → names.Asker) (weak : Str → Prop)
    (lenient : Prop) (failed : N → Prop) : Prop where
  settled : ∀ w n b w', inst.settled w n = ok (b, w') → failed w → failed w'
  «export» : ∀ w r text o w', inst.export w r text = ok (o, w') → failed w → failed w'
  optional : ∀ w, inst.optional w = ok true → optional
  shared : ∀ w n, inst.shared w n = ok true → shared n
  asker : ∀ w n a w', inst.asker w n = ok (a, w') → a = who n ∧ (failed w → failed w')
  weak : ∀ w n b w', inst.weak w n = ok (b, w') → (b = true → weak n) ∧ (failed w → failed w')
  stub : ∀ w n w', inst.stub w n = ok w' → failed w'
  no_export : ∀ w n w', inst.no_export w n = ok w' → (failed w → failed w') ∧ (lenient ∨ failed w')

/-- Why a name that nothing defines can stay missing. An entry point can only be a library's. -/
def Excused (optional : Prop) (shared : Str → Prop) (who : Str → names.Asker) (weak : Str → Prop) (lenient : Prop) (n : Str) : Prop :=
  optional ∨ shared n ∨ who n = .Export ∧ (weak n ∨ lenient)

variable {optional lenient : Prop} {shared weak : Str → Prop} {who : Str → names.Asker} {failed : N → Prop}

private theorem missing_right (a : Holds inst optional shared who weak lenient failed) {w w' : N} {n}
    (run : names.missing inst w n = ok (.Ok (), w')) : (failed w → failed w') ∧ (failed w' ∨ Excused optional shared who weak lenient n) := by
  unfold names.missing at run
  obtain ⟨b, hb, run⟩ := PartialLoop.bound run
  cases b with
  | true => cases ok_inj run; exact ⟨id, .inr (.inl (a.optional _ hb))⟩
  | false =>
  obtain ⟨b, hs, run⟩ := PartialLoop.bound run
  cases b with
  | true => cases ok_inj run; exact ⟨id, .inr (.inr (.inl (a.shared _ _ hs)))⟩
  | false =>
  obtain ⟨⟨asks, w1⟩, ha, run⟩ := PartialLoop.bound run
  obtain ⟨is, up⟩ := a.asker _ _ _ _ ha
  cases asks with
  | Entry =>
    obtain ⟨e, _, run⟩ := PartialLoop.bound run
    cases ok_inj run
  | Library =>
    obtain ⟨w2, ht, run⟩ := PartialLoop.bound run
    cases ok_inj run
    exact ⟨fun _ => a.stub _ _ _ ht, .inl (a.stub _ _ _ ht)⟩
  | Export =>
    obtain ⟨⟨b, w2⟩, hw, run⟩ := PartialLoop.bound run
    obtain ⟨only_, up'⟩ := a.weak _ _ _ _ hw
    cases b with
    | true => cases ok_inj run; exact ⟨up' ∘ up, .inr (.inr (.inr ⟨is.symm, .inl (only_ rfl)⟩))⟩
    | false =>
      obtain ⟨w3, he, run⟩ := PartialLoop.bound run
      cases ok_inj run
      obtain ⟨up3, end_⟩ := a.no_export _ _ _ he
      exact ⟨up3 ∘ up' ∘ up, end_.elim (fun l => .inr (.inr (.inr ⟨is.symm, .inr l⟩))) .inl⟩

/-- **If a link goes on without an error, each name that it was asked for needs no definition, has one, or is excused.** -/
theorem names_granted (a : Answers inst quiet find) (h : Holds inst optional shared who weak lenient failed) {w w' : N} {asked : Slice String}
    {q q' : alloc.vec.Vec Ref} (run : names.export_names inst w asked q = ok (.Ok (), w', q')) (good : ¬failed w') :
    ∀ text ∈ asked.val, ∀ n, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref text = ok n →
      quiet n ∨ (find n).isSome = true ∨ Excused optional shared who weak lenient n := by
  unfold names.export_names at run
  obtain ⟨it, hi, run⟩ := PartialLoop.bound run
  cases ok_inj hi
  unfold names.export_names_loop at run
  let Right (text : String) := ∀ n, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref text = ok n →
    quiet n ∨ (find n).isSome = true ∨ Excused optional shared who weak lenient n
  suffices failed w' ∨ ∀ text ∈ asked.val, Right text from this.resolve_left good
  refine PartialLoop.returns (fun x : core.slice.iter.Iter String × N × alloc.vec.Vec Ref => x.1.slice.val = asked.val ∧
      (failed x.2.1 ∨ ∀ j text, j < x.1.i → asked.val[j]? = some text → Right text))
    (fun y : core.result.Result Unit anyhow.Error × N × alloc.vec.Vec Ref => y.1 = .Ok () → failed y.2.1 ∨ ∀ text ∈ asked.val, Right text) ?_
    ⟨rfl, .inr fun _ _ lt => (Nat.not_lt_zero _ lt).elim⟩ run rfl
  rintro ⟨it, w1, q1⟩ x ⟨same, past⟩ step
  dsimp only at same past step
  unfold names.export_names_loop.body at step
  obtain ⟨⟨o, it1⟩, hn, step⟩ := PartialLoop.bound step
  obtain ⟨at_, next⟩ := next_slice hn
  rw [same] at at_
  cases o with
  | none =>
    cases ok_inj step
    refine fun _ => past.imp id fun past text mem => ?_
    obtain ⟨j, hj⟩ := List.getElem?_of_mem mem
    exact past j text (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).1 (List.getElem?_eq_none_iff.mp at_)) hj
  | some text =>
  cases next (by simp)
  simp only [uncurry] at step
  obtain ⟨n, hs, step⟩ := PartialLoop.bound step
  have finish : ∀ w2 : N, (failed w1 → failed w2) → (failed w2 ∨ quiet n ∨ (find n).isSome = true ∨ Excused optional shared who weak lenient n) →
      failed w2 ∨ ∀ j text, j < it.i+1 → asked.val[j]? = some text → Right text := by
    intro w2 up now
    refine past.elim (.inl ∘ up) fun past => now.imp id fun now j text' lt hj => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · exact past j text' lt hj
    · cases Option.some.inj (hj.symm.trans at_)
      intro n' hn'
      cases ok_inj (hn'.symm.trans hs)
      exact now
  obtain ⟨⟨b, w2⟩, ht, step⟩ := PartialLoop.bound step
  have up := h.settled _ _ _ _ ht
  cases b with
  | true => cases ok_inj step; exact ⟨same, finish _ up (.inr (.inl (a.settled _ _ _ ht)))⟩
  | false =>
  obtain ⟨o1, hd, step⟩ := PartialLoop.bound step
  have found := a.definition _ _ _ hd
  cases o1 with
  | none =>
    obtain ⟨⟨r, w3⟩, hm, step⟩ := PartialLoop.bound step
    obtain ⟨cf, hc, step⟩ := PartialLoop.bound step
    cases r with
    | Ok u =>
      cases ok_inj hc
      cases ok_inj step
      obtain ⟨up', now⟩ := missing_right h hm
      exact ⟨same, finish _ (up' ∘ up) (now.imp id fun e => .inr (.inr e))⟩
    | Err e =>
      cases ok_inj hc
      obtain ⟨r1, hr, step⟩ := PartialLoop.bound step
      cases ok_inj step
      exact fun e => (residual_err hr e).elim
  | some p =>
    obtain ⟨r, text'⟩ := p
    obtain ⟨⟨r1, w3⟩, he, step⟩ := PartialLoop.bound step
    obtain ⟨cf, hc, step⟩ := PartialLoop.bound step
    cases r1 with
    | Ok u =>
      cases ok_inj hc
      obtain ⟨q2, hq, step⟩ := PartialLoop.bound step
      cases ok_inj step
      exact ⟨same, finish _ (h.export _ _ _ _ _ he ∘ up) (.inr (.inr (.inl (by rw [← found]; rfl))))⟩
    | Err e =>
      cases ok_inj hc
      obtain ⟨r2, hr, step⟩ := PartialLoop.bound step
      cases ok_inj step
      exact fun e => (residual_err hr e).elim

#print axioms names_exact
#print axioms names_granted
end WasmNames
