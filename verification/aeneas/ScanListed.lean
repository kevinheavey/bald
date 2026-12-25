import ScanRecord

/-! The scan can use a prepared list of a member's definitions instead of its symbols. It writes down the same for each of them. -/
open Aeneas Aeneas.Std Result
open bald_resolve_extract_pipeline
open PartialLoop ScanRecord
set_option linter.unusedSimpArgs false
namespace ScanListed
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-- What one definition writes down. -/
def entryNames (t : bald_resolve_lazy_table.LazyTable) (p : Name × Kind) : Result (List (Name × Kind)) := do
  let own ← wants p.1 p.2
  let plain ← p.1.default_plain t
  match plain with
  | none => ok own
  | some e' => do
    let more ← wants e' p.2
    ok (own ++ more)

/-- A row of the symbols writes down the same as its entry on the list. -/
theorem same_names {t : bald_resolve_lazy_table.LazyTable} {y : Symbol} {e : Name} {k : Kind}
    (is : bald_resolve_extract_queue.defines y = ok (some k)) : rowNames t (y,some e) = entryNames t (e,k) := by
  unfold rowNames entryNames
  rw [is,bind_ok]
  rfl

/-- The next item of a list. -/
theorem one_next {α : Type} {s : Slice α} {k : Nat} {c : Std.Usize} {y}
    (run : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter α) ⟨⟨s,k⟩,c⟩ = ok y) :
    match s.val[k]? with
    | some x => ∃ c' : Std.Usize, y = (some (c,x),⟨⟨s,k+1⟩,c'⟩) ∧ c'.val = c.val + 1
    | none => y.1 = none := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at run
  obtain ⟨⟨o,i⟩,step,run⟩ := bound run
  change core.slice.iter.IteratorSliceIter.next ⟨s,k⟩ = _ at step
  cases rest : s.val.drop k with
  | cons x xs =>
    have here : s.val[k]? = some x := by rw [← List.head?_drop,rest]; rfl
    rw [(LoopRounds.item s k x xs rest).1] at step
    rw [here]
    cases ok_inj step
    obtain ⟨c',sum,run⟩ := bound run
    cases ok_inj run
    refine ⟨c',rfl,?_⟩
    have := UScalar.add_equiv c 1#usize
    rw [sum] at this
    simpa using this.2.1
  | nil =>
    have here : s.val[k]? = none := List.getElem?_eq_none_iff.mpr (List.drop_eq_nil_iff.mp rest)
    rw [LoopRounds.noItem s k rest] at step
    rw [here]
    cases ok_inj step
    cases ok_inj run
    rfl

section
variable {A B R : Type} {inst : bald_resolve_extract_symbols.Record R A B} {r : R}

private theorem wants_step {a0 : A} {b0 : B} {l : List (Name × Kind)} {a a' : A} {b b' : B} {e : Name} {k : Kind} (so : Wrotes inst r a0 b0 l a b)
    (run : (do let several ← e.multi
               if several then inst.record r a b e k else do
                 let twice ← e.dup
                 if twice then inst.record r a b e k else ok (a,b)) = ok (a',b')) :
    ∃ more, wants e k = ok more ∧ Wrotes inst r a0 b0 (l ++ more) a' b' := by
  unfold wants
  obtain ⟨several,h1,run⟩ := bound run
  rw [h1,bind_ok]
  cases several with
  | true => exact ⟨_,rfl,.snoc so run⟩
  | false =>
    obtain ⟨twice,h2,run⟩ := bound run
    simp only [Bool.false_eq_true,ite_false,h2,bind_ok]
    cases twice with
    | true => exact ⟨_,rfl,.snoc so run⟩
    | false => obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_inj run); exact ⟨_,rfl,by simpa using so⟩

theorem listed_exact {t : bald_resolve_lazy_table.LazyTable} {defs : Slice (Name × Kind)} {a a' : A} {b b' : B}
    (run : bald_resolve_extract_symbols.raise_and_record_listed inst t defs r a b = ok (a',b')) :
    ∃ ls, List.Forall₂ (fun p l => entryNames t p = ok l) defs.val ls ∧ Wrotes inst r a b ls.flatten a' b' := by
  unfold bald_resolve_extract_symbols.raise_and_record_listed at run
  obtain ⟨i,h1,run⟩ := bound run
  cases ok_inj (show ok (⟨defs,0⟩ : core.slice.iter.Iter (Name × Kind)) = ok i from h1)
  obtain ⟨en,h3,run⟩ := bound run
  cases ok_inj (show ok (⟨⟨defs,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Name × Kind))) = ok en from h3)
  unfold bald_resolve_extract_symbols.raise_and_record_listed_loop at run
  refine Gives.loops (fun st => ∃ (k : Nat) (c : Std.Usize) (ls : List (List (Name × Kind))), st.1 = ⟨⟨defs,k⟩,c⟩ ∧
      List.Forall₂ (fun p l => entryNames t p = ok l) (defs.val.take k) ls ∧ Wrotes inst r a b ls.flatten st.2.1 st.2.2)
    (post := fun z => ∃ ls, List.Forall₂ (fun p l => entryNames t p = ok l) defs.val ls ∧ Wrotes inst r a b ls.flatten z.1 z.2)
    ?_ ⟨0,_,[],rfl,by simp,.nil⟩ _ run
  rintro ⟨_,a1,b1⟩ ⟨at_,c,ls,rfl,each,so⟩ res step
  dsimp only at so step
  unfold bald_resolve_extract_symbols.raise_and_record_listed_loop.body at step
  obtain ⟨⟨o,it⟩,next,step⟩ := bound step
  have next := one_next next
  cases found : defs.val[at_]? with
  | none =>
    rw [found] at next
    dsimp only at next
    subst next
    cases ok_inj step
    rw [List.take_of_length_le (List.getElem?_eq_none_iff.mp found)] at each
    exact ⟨ls,each,so⟩
  | some p =>
    rw [found] at next
    obtain ⟨c',eq,_⟩ := next
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨e,k⟩ := p
    have grow {l : List (Name × Kind)} {a2 b2} (names : entryNames t (e,k) = ok l) (so' : Wrotes inst r a b (ls.flatten ++ l) a2 b2) :
        ∃ (k' : Nat) (c : Std.Usize) (ls : List (List (Name × Kind))), (⟨⟨defs,at_+1⟩,c'⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Name × Kind))) = ⟨⟨defs,k'⟩,c⟩ ∧
          List.Forall₂ (fun p l => entryNames t p = ok l) (defs.val.take k') ls ∧ Wrotes inst r a b ls.flatten a2 b2 := by
      refine ⟨at_+1,c',ls ++ [l],rfl,?_,by simpa using so'⟩
      rw [List.take_add_one,found]
      exact List.rel_append each (.cons names .nil)
    simp only [uncurry] at step
    obtain ⟨_,_,step⟩ := bound step
    obtain ⟨ahead,_,step⟩ := bound step
    obtain ⟨it2,h5,step⟩ := bound step
    have same : it2 = ⟨⟨defs,at_+1⟩,c'⟩ := by
      cases ahead with
      | none => exact (ok_inj h5).symm
      | some q =>
        obtain ⟨_,_,h5⟩ := bound h5
        exact (ok_inj h5).symm
    subst same
    obtain ⟨_,_,walk⟩ := bound step
    obtain ⟨several,h6,walk⟩ := bound walk
    obtain ⟨⟨a2,b2⟩,h7,walk⟩ := bound walk
    obtain ⟨own,h8,so2⟩ := wants_step (e := e) (k := k) so (a' := a2) (b' := b2) (by
      change e.multi = ok several at h6
      rw [h6,bind_ok]; exact h7)
    obtain ⟨plain,h9,walk⟩ := bound walk
    change e.default_plain t = ok plain at h9
    have start (more) (h : (match plain with | none => ok own | some e' => do let more ← wants e' k; ok (own ++ more)) = ok more) :
        entryNames t (e,k) = ok more := by
      unfold entryNames
      dsimp only
      rw [h8,bind_ok,h9,bind_ok]
      exact h
    cases plain with
    | none => cases ok_inj walk; exact grow (start _ rfl) so2
    | some e' =>
      have last {a3 b3 more} (h : wants e' k = ok more) (so3 : Wrotes inst r a b (ls.flatten ++ own ++ more) a3 b3) :=
        grow (l := own ++ more) (start _ (by dsimp only; rw [h,bind_ok])) (by rw [← List.append_assoc]; exact so3)
      obtain ⟨several',h10,walk⟩ := bound walk
      change e'.multi = ok several' at h10
      cases several' with
      | true =>
        obtain ⟨⟨a3,b3⟩,h11,walk⟩ := bound walk
        cases ok_inj walk
        obtain ⟨more,h12,so3⟩ := wants_step (e := e') (k := k) so2 (a' := a3) (b' := b3) (by rw [h10,bind_ok]; exact h11)
        exact last h12 so3
      | false =>
        obtain ⟨twice,h11,walk⟩ := bound walk
        change e'.dup = ok twice at h11
        cases twice with
        | true =>
          obtain ⟨⟨a3,b3⟩,h12,walk⟩ := bound walk
          cases ok_inj walk
          obtain ⟨more,h13,so3⟩ := wants_step (e := e') (k := k) so2 (a' := a3) (b' := b3) (by
            rw [h10,bind_ok]; simp only [Bool.false_eq_true,ite_false,h11,bind_ok,ite_true]; exact h12)
          exact last h13 so3
        | false =>
          cases ok_inj walk
          obtain ⟨more,h13,so3⟩ := wants_step (e := e') (k := k) so2 (a' := a2) (b' := b2) (by
            rw [h10,bind_ok]; simp only [Bool.false_eq_true,ite_false,h11,bind_ok])
          exact last h13 so3
end

#print axioms listed_exact
end ScanListed
