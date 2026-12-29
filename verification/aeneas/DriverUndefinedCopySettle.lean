import DriverUndefinedCopyRest

/-! Locate the cursor inside the translated settlement. This works with
nonempty defsyms and forced names. No rank or definition invariant on
the final rows is needed for the ID calculation. -/
open Aeneas Aeneas.Std Result bald_resolve_assign
open LinkReference.Equivalence.DriverSavedCursor
open private unbind equal taken define_loop at_split at_join from OrderedNames
namespace DriverUndefinedCopy
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

variable {σ O : Type} [Foreign σ]
  {look : bald_resolve_names.NameIndex (σ := σ) → List Nat → Option Nat}
  {spell : bald_global_name.ShortBytes (σ := σ) → List Nat}
  {sh sh' : bald_resolve_names.NameIndex (σ := σ)}
  {xs ys : List (bald_resolve_types.Global (σ := σ))} {ns : List (List Nat)}

private theorem grows (tab : Tabled look spell sh xs) (nextTab : Tabled look spell sh' ys)
    (preserve : ∀ n i, look sh n = some i → look sh' n = some i) :
    xs.length ≤ ys.length := by
  by_contra! lt
  have hit := preserve _ _ ((tab _ _).mpr ⟨_,List.getElem?_eq_getElem lt,rfl⟩)
  obtain ⟨_,row,_⟩ := (nextTab _ _).mp hit
  simp at row

private theorem sameSize (tab : Tabled look spell sh xs) (step : Next look spell sh xs ns sh' ys)
    (present : ∀ n ∈ ns, ∃ i, look sh n = some i) : ys.length = xs.length := by
  apply Nat.le_antisymm _ (grows tab step.tabled step.numbers)
  by_contra! lt
  let n := spell (ys[xs.length]).name
  have row := List.getElem?_eq_getElem lt
  have hit : look sh' n = some xs.length := (step.tabled _ _).mpr ⟨_,row,rfl⟩
  have old : ∃ i, look sh n = some i := by
    by_cases h : n ∈ ns
    · exact present n h
    · have here := at_join hit row
      rw [step.others n h] at here
      obtain ⟨i,l,_⟩ := at_split here
      exact ⟨i,l⟩
  obtain ⟨i,l⟩ := old
  have eq := Option.some.inj ((step.numbers _ _ l).symm.trans hit)
  rw [eq] at l
  obtain ⟨_,bad,_⟩ := (tab _ _).mp l
  simp at bad

variable [Calls σ] {keys : bald_input_name.NameHashKeys (σ := σ)}
  {f : CallsOn σ O} {plan : order.Plan}

/-- Classification sees a mutable slice on this route. Only its length
is relevant here. In particular Binds supplies this via its second field. -/
def SliceBind (f : CallsOn σ O) : Prop :=
  ∀ {s sh gs v r}, (hooks f).bind s sh gs v = ok r → r.2.1.val.length = gs.val.length

theorem settle (finds : Finds look spell keys) (idle : Idle (hooks f)) (slice : SliceBind f)
    {arena values s r} {gs : alloc.vec.Vec (bald_resolve_types.Global (σ := σ))}
    (few : gs.val.length + 3 + plan.numbers.val.length + plan.forced.val.length < 2^32)
    (tabled : Tabled look spell sh gs.val)
    (ran : order.settle (hooks f) arena sh gs values keys plan s = ok r) :
    let t := r.2.2.2.2
    gs.val.length ≤ t.first ∧ t.first ≤ r.2.2.1.val.length ∧
    ((plan.bounds = true → ∀ n, Three n → ∃ i, look sh n = some i) → t.first = gs.val.length) ∧
    ids t.undefined = ids s.undefined ++ List.range' t.first (r.2.2.1.val.length - t.first) ∧
    (∀ {may must}, Binds (hooks f) spell may must → ∀ i < t.first,
      ∃ n, look r.2.1 n = some i ∧ (plan.bounds = true ∧ Three n ∨ look sh n = some i)) := by
  unfold order.settle at ran
  obtain ⟨⟨bounds,sh1,gs1,s1⟩,take,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨⟨a2,sh2,gs2,s2,v2⟩,before,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨⟨a3,gs3,sh3,v3⟩,numbers_,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨⟨a4,sh4,gs4,s4,v4⟩,between,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨⟨a5,gs5,sh5⟩,forced_,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨⟨a6,sh6,gs6,s6,v6⟩,behind,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨⟨sh7,gs7,s7,v7⟩,bind_,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨⟨sh8,gs8,s8,v8⟩,alias_,ran⟩ := unbind ran
  simp only [uncurry,alloc.vec.Vec.deref_mut,lift,bind_ok] at ran
  obtain ⟨gs9,last,ran⟩ := unbind ran
  rw [← equal ran]
  have len := slice bind_
  simp only at len
  obtain ⟨e,l⟩ := idle.numbers before; simp only at e l; subst gs1 sh1
  obtain ⟨e,l⟩ := idle.forced between; simp only at e l; subst gs3 sh3
  obtain ⟨e,l⟩ := idle.after behind; simp only at e l; subst gs5 sh5
  obtain ⟨e,l⟩ := idle.aliases alias_; simp only at e l; subst gs7 sh7
  obtain ⟨names,limit,mem,first,_⟩ := taken finds idle (by omega) tabled take
  have size1 := first.size
  have second := numbers_exact finds (by omega) first.tabled numbers_
  have size2 := second.size
  have rowed : (rows plan.numbers.val).length ≤ plan.numbers.val.length := by
    unfold rows; exact (List.length_filter_le _ _).trans (by simp)
  have third := names_exact finds (by omega) second.tabled forced_
  obtain ⟨it,start,last⟩ := unbind last
  cases equal start
  obtain ⟨size9,_⟩ := define_loop (alloc.vec.Vec.deref bounds) bounds.val 0 _ _ (by simp [alloc.vec.Vec.deref]) last
  change gs9.val.length = gs8.val.length at size9
  have final := size9.trans len
  have origin : ∀ {may must}, Binds (hooks f) spell may must → ∀ i < gs2.val.length,
      ∃ n, look sh8 n = some i ∧ (plan.bounds = true ∧ Three n ∨ look sh n = some i) := by
    intro may must binds i lt
    have eq : sh8 = sh6 := (binds bind_).1
    let n := spell (gs2.val[i]).name
    have pos := List.getElem?_eq_getElem lt
    have hit : look sh2 n = some i := (first.tabled _ _).mpr ⟨_,pos,rfl⟩
    rw [eq]
    refine ⟨n,third.numbers _ _ (second.numbers _ _ hit),?_⟩
    by_cases h : n ∈ names
    · exact .inl ((mem n).mp h)
    have here := at_join hit pos
    rw [first.others n h] at here
    obtain ⟨j,l,_⟩ := at_split here
    have := Option.some.inj ((first.numbers _ _ l).symm.trans hit)
    exact .inr (this ▸ l)
  simp only [hooks,resetSteps] at before
  obtain ⟨⟨_,_,_,_,_⟩,_,h⟩ := unbind before
  cases equal h
  simp only [hooks] at between behind alias_
  obtain ⟨⟨_,_,_,_,_⟩,_,h⟩ := unbind between
  cases equal h
  obtain ⟨⟨_,_,_,_,_⟩,_,h⟩ := unbind behind
  cases equal h
  simp only [hooks,bindSteps] at bind_
  obtain ⟨w,add,rest⟩ := unbind bind_
  obtain ⟨⟨_,_,_,_⟩,_,h⟩ := unbind rest
  cases equal h
  obtain ⟨⟨_,_,_,_⟩,_,h⟩ := unbind alias_
  cases equal h
  refine ⟨grows tabled first.tabled first.numbers,?_,?_,?_,origin⟩
  · exact le_trans (grows first.tabled second.tabled second.numbers) ((grows second.tabled third.tabled third.numbers).trans final.ge)
  · intro known
    exact sameSize tabled first fun n hn => known ((mem n).mp hn).1 n ((mem n).mp hn).2
  · have h := appended add
    simp only [gathered take] at h
    change ids w = ids s.undefined ++ List.range' gs2.val.length (gs9.val.length - gs2.val.length)
    rw [final]
    exact h

#print axioms settle
end DriverUndefinedCopy
