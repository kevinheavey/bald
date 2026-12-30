import MachoLiveVisit

/-! The rounds of the walk. Sections marked S_ATTR_LIVE_SUPPORT stay if something that they refer to does, so the walk goes on as long as one of
these joins. When it ends, none is left out that should be there. -/
open Aeneas Aeneas.Std Result bald_macho_live
open PartialLoop (bound)
namespace MachoLiveSettle
set_option linter.unusedSimpArgs false

abbrev Ref := MachoLiveVisit.Ref
variable {T : Type} {inst : walk.Rounds T}

/-- What a walk is asked to do. `Marked t` are the atoms that it has marked. `Done t` says that all they lead to is marked as well, and
`Todo t new` that it isn't yet for the atoms `new`. `Wakes t a` is a reason for `a` to live. -/
structure Contract (inst : walk.Rounds T) (Marked : T → Ref → Prop) (Done : T → Prop) (Todo : T → List Ref → Prop) (Wakes : T → Ref → Prop) : Prop where
  run : ∀ t (new : alloc.vec.Vec Ref) support t', Todo t new.val → inst.run t new support = ok t' → Done t' ∧ ∀ a, Marked t a → Marked t' a
  is_marked : ∀ t a b, inst.is_marked t a = ok b → (b = true ↔ Marked t a)
  supported : ∀ t a, inst.supported t a = ok false → ¬Wakes t a
  start : ∀ t, Done t → Todo t []
  mark : ∀ t a new t', Todo t new → inst.mark t a = ok t' → Todo t' (new ++ [a]) ∧ Marked t' a ∧ ∀ b, Marked t b → Marked t' b

variable {Marked : T → Ref → Prop} {Done : T → Prop} {Todo : T → List Ref → Prop} {Wakes : T → Ref → Prop}

private theorem next_slice {α : Type} {it it' : core.slice.iter.Iter α} {o} (h : core.slice.iter.IteratorSliceIter.next it = ok (o, it')) :
    it.slice.val[it.i]? = o ∧ (o ≠ none → it' = ⟨it.slice, it.i+1⟩) := by
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · cases ok_injective h; exact ⟨List.getElem?_eq_getElem _, fun _ => rfl⟩
  next ge => cases ok_injective h; exact ⟨List.getElem?_eq_none (by simpa using ge), fun h => (h rfl).elim⟩

private theorem push_ok {v w : alloc.vec.Vec Ref} {n : Ref} (h : alloc.vec.Vec.push v n = ok w) : w.val = v.val ++ [n] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases ok_injective h; simp
  · simp at h

private theorem next_owned {it it' : alloc.vec.into_iter.IntoIter Ref} {o} (h : alloc.vec.into_iter.IteratorIntoIter.next it = ok (o, it')) :
    (o = none ∧ it.val = []) ∨ ∃ a, o = some a ∧ it.val = a :: it'.val := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next at h
  split at h
  · rename_i e; cases ok_injective h; exact .inl ⟨rfl, e⟩
  · rename_i a l e; cases ok_injective h; exact .inr ⟨a, rfl, by simpa using e⟩

/-- Those that don't join are marked, or have no reason to live. -/
private theorem sorted_out (c : Contract inst Marked Done Todo Wakes) {t : T} {it : alloc.vec.into_iter.IntoIter Ref} {join rest join' rest' : alloc.vec.Vec Ref}
    (run : walk.settle_loop0_loop0 inst it t join rest = ok (join', rest')) : (∀ a, a ∈ join.val ∨ a ∈ rest.val → a ∈ join'.val ∨ a ∈ rest'.val) ∧
      ∀ a ∈ it.val, Marked t a ∨ a ∈ join'.val ∨ a ∈ rest'.val ∧ ¬Wakes t a := by
  unfold walk.settle_loop0_loop0 at run
  refine PartialLoop.returns (fun x : alloc.vec.into_iter.IntoIter Ref × alloc.vec.Vec Ref × alloc.vec.Vec Ref =>
      (∀ a ∈ join.val, a ∈ x.2.1.val) ∧ (∀ a ∈ rest.val, a ∈ x.2.2.val) ∧
        ∀ a ∈ it.val, a ∈ x.1.val ∨ Marked t a ∨ a ∈ x.2.1.val ∨ a ∈ x.2.2.val ∧ ¬Wakes t a)
    (fun y : alloc.vec.Vec Ref × alloc.vec.Vec Ref => (∀ a, a ∈ join.val ∨ a ∈ rest.val → a ∈ y.1.val ∨ a ∈ y.2.val) ∧
      ∀ a ∈ it.val, Marked t a ∨ a ∈ y.1.val ∨ a ∈ y.2.val ∧ ¬Wakes t a) ?_ ⟨fun _ h => h, fun _ h => h, fun _ h => .inl h⟩ run
  rintro ⟨it1, j, r⟩ y ⟨kj, kr, all⟩ step
  dsimp only at kj kr all step
  unfold walk.settle_loop0_loop0.body at step
  obtain ⟨⟨o, it2⟩, hn, step⟩ := bound step
  rcases next_owned hn with ⟨rfl, e⟩ | ⟨a, rfl, e⟩
  · cases ok_injective step
    exact ⟨fun a h => h.imp (kj a) (kr a), fun a h => (all a h).resolve_left (by simp [e])⟩
  simp only [uncurry] at step
  obtain ⟨b, hb, step⟩ := bound step
  -- What becomes of `a`, and that the others stay where they are.
  have finish : ∀ j' r' : alloc.vec.Vec Ref, (∀ a ∈ j.val, a ∈ j'.val) → (∀ a ∈ r.val, a ∈ r'.val) → Marked t a ∨ a ∈ j'.val ∨ a ∈ r'.val ∧ ¬Wakes t a →
      (∀ a ∈ join.val, a ∈ j'.val) ∧ (∀ a ∈ rest.val, a ∈ r'.val) ∧
        ∀ a ∈ it.val, a ∈ it2.val ∨ Marked t a ∨ a ∈ j'.val ∨ a ∈ r'.val ∧ ¬Wakes t a := by
    intro j' r' uj ur now
    refine ⟨fun a h => uj a (kj a h), fun a h => ur a (kr a h), fun x h => ?_⟩
    rcases all x h with h | h | h | ⟨h, no⟩
    · rw [e] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact .inr now
      · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (uj x h)))
    · exact .inr (.inr (.inr ⟨ur x h, no⟩))
  cases b with
  | true => cases ok_injective step; exact finish j r (fun _ h => h) (fun _ h => h) (.inl ((c.is_marked _ _ _ hb).mp rfl))
  | false =>
  obtain ⟨b, hs, step⟩ := bound step
  cases b with
  | true =>
    obtain ⟨j', pushed, step⟩ := bound step
    cases ok_injective step
    exact finish j' r (fun _ h => by rw [push_ok pushed]; exact List.mem_append_left _ h) (fun _ h => h) (.inr (.inl (by rw [push_ok pushed]; simp)))
  | false =>
    obtain ⟨r', pushed, step⟩ := bound step
    cases ok_injective step
    exact finish j r' (fun _ h => h) (fun _ h => by rw [push_ok pushed]; exact List.mem_append_left _ h)
      (.inr (.inr ⟨by rw [push_ok pushed]; simp, c.supported _ _ hs⟩))

private theorem all_marked (c : Contract inst Marked Done Todo Wakes) {t t' : T} {v : alloc.vec.Vec Ref} (todo : Todo t [])
    (run : walk.settle_loop0_loop1 inst ⟨alloc.vec.Vec.deref v, 0⟩ t = ok t') : Todo t' v.val ∧ (∀ a ∈ v.val, Marked t' a) ∧ ∀ a, Marked t a → Marked t' a := by
  unfold walk.settle_loop0_loop1 at run
  have same : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  refine PartialLoop.returns (fun x : core.slice.iter.Iter Ref × T => x.1.slice.val = v.val ∧ Todo x.2 (v.val.take x.1.i) ∧
      (∀ a ∈ v.val.take x.1.i, Marked x.2 a) ∧ ∀ a, Marked t a → Marked x.2 a)
    (fun t' => Todo t' v.val ∧ (∀ a ∈ v.val, Marked t' a) ∧ ∀ a, Marked t a → Marked t' a) ?_ ⟨same, by simpa using todo, by simp, fun _ h => h⟩ run
  rintro ⟨it, t1⟩ y ⟨here, todo, done_, up⟩ step
  dsimp only at here todo done_ up step
  unfold walk.settle_loop0_loop1.body at step
  obtain ⟨⟨o, it2⟩, hn, step⟩ := bound step
  obtain ⟨at_, next⟩ := next_slice hn
  rw [here] at at_
  cases o with
  | none =>
    cases ok_injective step
    rw [List.take_of_length_le (List.getElem?_eq_none_iff.mp at_)] at todo done_
    exact ⟨todo, done_, up⟩
  | some a =>
    cases next (by simp)
    simp only [uncurry] at step
    obtain ⟨t2, marked, step⟩ := bound step
    cases ok_injective step
    obtain ⟨todo, now, keep⟩ := c.mark _ _ _ _ todo marked
    have grown : v.val.take (it.i+1) = v.val.take it.i ++ [a] := by rw [List.take_add_one, at_]; rfl
    refine ⟨here, by rw [grown]; exact todo, fun b h => ?_, fun b h => keep b (up b h)⟩
    rw [grown, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact keep b (done_ b h)
    · exact now

/-- **When the walk ends, all is marked that marked atoms lead to, and each atom of `support` that has a reason to live.** -/
theorem settle_exact (c : Contract inst Marked Done Todo Wakes) {t t' : T} {frontier support : alloc.vec.Vec Ref} (todo : Todo t frontier.val)
    (run : walk.settle inst t frontier support = ok t') :
    Done t' ∧ (∀ a, Marked t a → Marked t' a) ∧ ∀ a ∈ support.val, Wakes t' a → Marked t' a := by
  unfold walk.settle walk.settle_loop0 at run
  refine PartialLoop.returns (fun x : T × alloc.vec.Vec Ref × alloc.vec.Vec Ref => Todo x.1 x.2.1.val ∧ (∀ a, Marked t a → Marked x.1 a) ∧
      ∀ a ∈ support.val, Marked x.1 a ∨ a ∈ x.2.2.val)
    (fun t' => Done t' ∧ (∀ a, Marked t a → Marked t' a) ∧ ∀ a ∈ support.val, Wakes t' a → Marked t' a) ?_ ⟨todo, fun _ h => h, fun _ h => .inr h⟩ run
  rintro ⟨t1, new, left⟩ y ⟨todo, up, all⟩ step
  dsimp only at todo up all step
  unfold walk.settle_loop0.body at step
  obtain ⟨t2, ran, step⟩ := bound step
  obtain ⟨done_, keep⟩ := c.run _ _ _ _ todo ran
  obtain ⟨it, hi, step⟩ := bound step
  cases ok_injective hi
  obtain ⟨⟨join, rest⟩, sort_, step⟩ := bound step
  obtain ⟨_, out⟩ := sorted_out c sort_
  simp only [uncurry] at step
  obtain ⟨b, empty, step⟩ := bound step
  split at step
  · rename_i yes
    cases ok_injective step
    have none_ : join.val = [] := by
      cases ok_injective empty
      simpa using yes
    refine ⟨done_, fun a h => keep a (up a h), fun a h wakes => ?_⟩
    rcases all a h with h | h
    · exact keep a h
    · rcases out a h with h | h | ⟨_, no⟩
      · exact h
      · simp [none_] at h
      · exact (no wakes).elim
  · obtain ⟨it1, hi, step⟩ := bound step
    cases ok_injective hi
    obtain ⟨t3, marks, step⟩ := bound step
    cases ok_injective step
    obtain ⟨todo, now, keep'⟩ := all_marked c (c.start _ done_) marks
    refine ⟨todo, fun a h => keep' a (keep a (up a h)), fun a h => ?_⟩
    rcases all a h with h | h
    · exact .inl (keep' a (keep a h))
    · rcases out a h with h | h | ⟨h, _⟩
      · exact .inl (keep' a h)
      · exact .inl (now a h)
      · exact .inr h

#print axioms settle_exact
end MachoLiveSettle
