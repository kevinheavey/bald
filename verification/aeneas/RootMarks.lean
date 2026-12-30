import ChaseSteps

/-! The roots of a link: each section on a list that the link keeps is marked, and put on the worklist if that is new. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_unwind.roots
open ScanFrames ChaseWaiting
namespace RootMarks
variable {R : Type} {roots : Roots R} {held : R → Set Id} {kept : Id → Prop}

/-- What the link answers: `kept` says which sections are roots, whatever is marked. -/
structure Answers (roots : Roots R) (held : R → Set Id) (kept : Id → Prop) : Prop where
  is_root : ∀ r s b, roots.is_root r s = ok b → (b = true ↔ kept s)
  mark : ∀ r s new r', roots.mark r s = ok (new,r') → (new = true ↔ s ∉ held r) ∧ held r' = insert s (held r)

/-- Exactly the kept sections of the list are marked in addition, and the new ones are on the worklist. -/
theorem mark_roots_exact (answers : Answers roots held kept) (sections : Slice Id) {w w' : alloc.vec.Vec Id} {r r' : R}
    (run : mark_roots roots sections w r = ok (w',r')) :
    held r' = held r ∪ {s | s ∈ sections.val ∧ kept s} ∧ ∀ n, n ∈ w'.val ↔ n ∈ w.val ∨ n ∈ held r' ∧ n ∉ held r := by
  simp only [mark_roots,bind_ok,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,mark_roots_loop] at run
  suffices ∀ (rest : List Id) (i : Nat) (w : alloc.vec.Vec Id) (r : R), sections.val.drop i = rest →
      loop (fun (x : core.slice.iter.Iter Id × alloc.vec.Vec Id × R) => mark_roots_loop.body roots x.1 x.2.1 x.2.2)
        (⟨sections,i⟩,w,r) = ok (w',r') →
      held r' = held r ∪ {s | s ∈ rest ∧ kept s} ∧ ∀ n, n ∈ w'.val ↔ n ∈ w.val ∨ n ∈ held r' ∧ n ∉ held r from
    this sections.val 0 w r rfl run
  intro rest
  induction rest with
  | nil =>
    intro i w r at_ run
    rw [LoopRounds.last (by simp only [mark_roots_loop.body,LoopRounds.noItem sections i at_,bind_ok,uncurry]; rfl)] at run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective run)
    exact ⟨by simp,fun n => ⟨.inl,fun h => h.elim id fun h => absurd h.1 h.2⟩⟩
  | cons s rest ih =>
    intro i w r at_ run
    obtain ⟨next,at_,-⟩ := LoopRounds.item sections i _ _ at_
    have step : ∃ w1 r1, mark_roots_loop.body roots ⟨sections,i⟩ w r = ok (.cont (⟨sections,i+1⟩,w1,r1)) ∧
        held r1 = held r ∪ {n | n = s ∧ kept s} ∧ ∀ n, n ∈ w1.val ↔ n ∈ w.val ∨ n ∈ held r1 ∧ n ∉ held r := by
      have some_ : ∃ y, mark_roots_loop.body roots ⟨sections,i⟩ w r = ok y := by
        rcases round run with ⟨x,body,_⟩ | body
        · exact ⟨_,body⟩
        · exact ⟨_,body⟩
      obtain ⟨y,body⟩ := some_
      rw [body]
      simp only [mark_roots_loop.body,next,bind_ok,uncurry] at body
      obtain ⟨b,ask,body⟩ := split body
      have is := answers.is_root _ _ _ ask
      cases b with
      | false =>
        have no : ¬kept s := fun h => by simpa using is.mpr h
        obtain rfl := ok_injective body
        exact ⟨w,r,rfl,by simp [no],fun n => ⟨.inl,fun h => h.elim id fun h => absurd h.1 h.2⟩⟩
      | true =>
        have yes := is.mp rfl
        simp only [ite_true] at body
        obtain ⟨⟨new,r1⟩,mark,body⟩ := split body
        obtain ⟨fresh,grown⟩ := answers.mark _ _ _ _ mark
        have set_ : held r1 = held r ∪ {n | n = s ∧ kept s} := by rw [grown]; ext n; simp [yes]
        cases new with
        | true =>
          simp only [uncurry,ite_true] at body
          obtain ⟨w1,push,body⟩ := split body
          obtain rfl := ok_injective body
          refine ⟨w1,r1,rfl,set_,fun n => ?_⟩
          rw [ChaseSteps.push_exact _ _ push,List.mem_append,List.mem_singleton,grown]
          have out := fresh.mp rfl
          constructor
          · rintro (h | rfl)
            · exact .inl h
            · exact .inr ⟨.inl rfl,out⟩
          · rintro (h | ⟨rfl | h,no⟩)
            · exact .inl h
            · exact .inr rfl
            · exact absurd h no
        | false =>
          simp only [uncurry,Bool.false_eq_true,ite_false] at body
          obtain rfl := ok_injective body
          have there : s ∈ held r := by by_contra no; simpa using fresh.mpr no
          have same : held r1 = held r := by rw [grown]; exact Set.insert_eq_of_mem there
          exact ⟨w,r1,rfl,set_,fun n => ⟨.inl,fun h => h.elim id fun h => absurd (same ▸ h.1) h.2⟩⟩
    obtain ⟨w1,r1,body,set_,list⟩ := step
    rw [LoopRounds.more body] at run
    obtain ⟨set2,list2⟩ := ih (i+1) w1 r1 at_ run
    refine ⟨?_,fun n => ?_⟩
    · rw [set2,set_]
      ext n
      simp only [Set.mem_union,Set.mem_ofPred_eq,List.mem_cons]
      constructor
      · rintro ((h | ⟨rfl,h⟩) | h)
        · exact .inl h
        · exact .inr ⟨.inl rfl,h⟩
        · exact .inr ⟨.inr h.1,h.2⟩
      · rintro (h | ⟨rfl | h,k⟩)
        · exact .inl (.inl h)
        · exact .inl (.inr ⟨rfl,k⟩)
        · exact .inr ⟨h,k⟩
    · have sub : held r ⊆ held r1 := by rw [set_]; exact Set.subset_union_left
      have sub2 : held r1 ⊆ held r' := by rw [set2]; exact Set.subset_union_left
      rw [list2,list]
      constructor
      · rintro ((h | h) | h)
        · exact .inl h
        · exact .inr ⟨sub2 h.1,h.2⟩
        · exact .inr ⟨h.1,fun yes => h.2 (sub yes)⟩
      · rintro (h | h)
        · exact .inl (.inl h)
        · by_cases mid : n ∈ held r1
          · exact .inl (.inr ⟨mid,h.2⟩)
          · exact .inr ⟨h.1,mid⟩

#print axioms mark_roots_exact
end RootMarks
