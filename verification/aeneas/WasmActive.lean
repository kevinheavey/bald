import WasmPermute

/-! Which objects are in the link once the replay is done (`bald_wasm_resolution::reorder::activate`). -/
open Aeneas Aeneas.Std Result bald_wasm_archive_resolve bald_wasm_archive_resolve.bald_wasm_resolution ParseRun
namespace WasmActive
open WasmWinner (index_slice)
variable {σ : Type} [Foreign σ] [Calls σ]

theorem updated {T : Type} {s t : Slice T} {i : Std.Usize} {x} (h : Slice.update s i x = ok t) : i.val < s.val.length ∧ t.val = s.val.set i.val x := by
  unfold Slice.update at h
  split at h
  · simp at h
  · rename_i seen
    exact ⟨(List.getElem?_eq_some_iff.mp seen).1,by rw [← same h]; simp⟩

/-- `f` is the object of a member. -/
def Holds (members : List (Option Std.Usize)) (f m : Nat) : Prop := ∃ s : Std.Usize, members[m]? = some (some s) ∧ s.val = f

/-- **An object is active if it was or belongs to a member, unless it belongs to one that wasm-ld doesn't extract.** -/
theorem activate_exact {active active' : Slice Bool} {members : Slice (Option Std.Usize)} {unreached : Slice Std.Usize}
    (run : reorder.activate active members unreached = ok active') :
    active'.val.length = active.val.length ∧ ∀ f < active.val.length, (active'.val[f]? = some true ↔
      (active.val[f]? = some true ∨ ∃ m, Holds members.val f m) ∧ ¬∃ m ∈ unreached.val, Holds members.val f m.val) := by
  unfold reorder.activate at run
  obtain ⟨it,into_,run⟩ := bind_ok.mp run
  have : it = ⟨members,0⟩ := by simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,eq_comm] using into_
  subst this
  obtain ⟨a1,on_,run⟩ := bind_ok.mp run
  obtain ⟨it,into_,run⟩ := bind_ok.mp run
  have : it = ⟨unreached,0⟩ := by simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,eq_comm] using into_
  subst this
  have on_ : a1.val.length = active.val.length ∧ ∀ f < active.val.length, (a1.val[f]? = some true ↔ active.val[f]? = some true ∨ ∃ m, Holds members.val f m) := by
    unfold reorder.activate_loop0 at on_
    refine PartialLoop.returns (inv := fun x => x.1.slice = members ∧ x.2.val.length = active.val.length ∧ ∀ f < active.val.length,
        (x.2.val[f]? = some true ↔ active.val[f]? = some true ∨ ∃ m < x.1.i, Holds members.val f m))
      (post := fun a => a.val.length = active.val.length ∧ ∀ f < active.val.length, (a.val[f]? = some true ↔ active.val[f]? = some true ∨ ∃ m, Holds members.val f m))
      ?_ ⟨rfl,rfl,by simp⟩ on_
    rintro ⟨it,a⟩ r ⟨rfl,size,all⟩ one
    simp only at size all one
    unfold reorder.activate_loop0.body at one
    obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
    obtain ⟨slice_,none_,some_⟩ := PartialLoop.next_element _ next
    simp only at slice_ none_ some_
    cases o with
    | none =>
      cases same one
      refine ⟨size,fun f lt => (all f lt).trans (or_congr Iff.rfl ⟨fun ⟨m,_,h⟩ => ⟨m,h⟩,fun ⟨m,s,h,e⟩ => ⟨m,?_,s,h,e⟩⟩)⟩
      exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h).1 (none_ rfl).1
    | some x =>
      obtain ⟨at_,step_⟩ := some_ x rfl
      have more : ∀ f, (∃ m < it'.i, Holds it.slice.val f m) ↔ (∃ m < it.i, Holds it.slice.val f m) ∨ ∃ s : Std.Usize, x = some s ∧ s.val = f := by
        intro f
        rw [step_]
        constructor
        · rintro ⟨m,lt,s,h,e⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
          · exact .inl ⟨m,l,s,h,e⟩
          · rw [at_] at h; exact .inr ⟨s,Option.some.inj h,e⟩
        · rintro (⟨m,lt,h⟩ | ⟨s,rfl,e⟩)
          · exact ⟨m,by omega,h⟩
          · exact ⟨it.i,by omega,s,at_,e⟩
      cases x with
      | none =>
        cases same one
        refine ⟨slice_,size,fun f lt => (all f lt).trans (or_congr Iff.rfl ?_)⟩
        simp only; rw [more f]; simp
      | some s =>
        obtain ⟨a2,got,one⟩ := bind_ok.mp one
        cases same one
        obtain ⟨lt',put⟩ := updated got
        refine ⟨slice_,by simp only; rw [put]; simpa using size,fun f lt => ?_⟩
        simp only
        rw [put,List.getElem?_set,more f]
        by_cases e : s.val = f
        · rw [ite_eq_left e,ite_eq_left lt']
          exact ⟨fun _ => .inr (.inr ⟨s,rfl,e⟩),fun _ => rfl⟩
        · rw [ite_eq_right e,all f lt]
          refine or_congr Iff.rfl ⟨.inl,fun h => h.elim (fun h => h) ?_⟩
          rintro ⟨s',e',h⟩; cases e'; exact absurd h e
  unfold reorder.activate_loop1 at run
  have last := PartialLoop.returns (inv := fun x => x.1.slice = unreached ∧ x.2.val.length = active.val.length ∧ ∀ f < active.val.length,
      (x.2.val[f]? = some true ↔ a1.val[f]? = some true ∧ ¬∃ m ∈ unreached.val.take x.1.i, Holds members.val f m.val))
    (post := fun a => a.val.length = active.val.length ∧ ∀ f < active.val.length, (a.val[f]? = some true ↔ a1.val[f]? = some true ∧ ¬∃ m ∈ unreached.val, Holds members.val f m.val))
    (by
      rintro ⟨it,a⟩ r ⟨rfl,size,all⟩ one
      simp only at size all one
      unfold reorder.activate_loop1.body at one
      obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
      obtain ⟨slice_,none_,some_⟩ := PartialLoop.next_element _ next
      simp only at slice_ none_ some_
      cases o with
      | none =>
        cases same one
        rw [List.take_of_length_le (none_ rfl).1] at all
        exact ⟨size,all⟩
      | some n =>
        obtain ⟨at_,step_⟩ := some_ n rfl
        have more : ∀ f, (∃ m ∈ it.slice.val.take it'.i, Holds members.val f m.val) ↔ (∃ m ∈ it.slice.val.take it.i, Holds members.val f m.val) ∨ Holds members.val f n.val := by
          intro f
          rw [step_,List.take_add_one,at_,Option.toList_some]
          simp only [List.mem_append,List.mem_singleton,or_and_right,exists_or,exists_eq_left]
        obtain ⟨x,hx,one⟩ := bind_ok.mp one
        have hx := index_slice hx
        cases x with
        | none =>
          cases same one
          refine ⟨slice_,size,fun f lt => ?_⟩
          simp only
          rw [all f lt,more f]
          refine and_congr Iff.rfl (not_congr ⟨.inl,fun h => h.elim (fun h => h) ?_⟩)
          rintro ⟨s,h,_⟩; rw [hx] at h; cases h
        | some s =>
          simp only at one
          obtain ⟨a2,got,one⟩ := bind_ok.mp one
          cases same one
          obtain ⟨lt',put⟩ := updated got
          refine ⟨slice_,by simp only; rw [put]; simpa using size,fun f lt => ?_⟩
          simp only
          rw [put,List.getElem?_set,more f]
          by_cases e : s.val = f
          · rw [ite_eq_left e,ite_eq_left lt']
            exact ⟨by simp,fun h => absurd (.inr ⟨s,hx,e⟩) h.2⟩
          · rw [ite_eq_right e,all f lt]
            refine and_congr Iff.rfl (not_congr ⟨.inl,fun h => h.elim (fun h => h) ?_⟩)
            rintro ⟨s',h,e'⟩; rw [hx] at h; cases h; exact absurd e' e) ⟨rfl,on_.1,by simp⟩ run
  exact ⟨last.1,fun f lt => by rw [last.2 f lt,on_.2 f lt]⟩

#print axioms activate_exact
end WasmActive
