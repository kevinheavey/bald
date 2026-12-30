import MachoSettle
import ParFold

/-! `keep` and `zeros_last` in `bald-macho-section-merge`: which atoms `settle` gets, whatever their order. -/
open Aeneas Aeneas.Std Result bald_macho_section_merge
open LoopInverse (step got indexed)
namespace MachoList
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Whether an atom gets a place of its own. -/
abbrev Stays (objects : Slice bald_macho_input.MachoObject) (folds : bald_macho_folds.Folds) (live : Option bald_macho_live_state.LiveSections) (atom : bald_macho_ids.AtomId) : Prop :=
  keep.closure.Insts.CoreOpsFunctionFnTupleShared11AtomIdBool.call (objects,folds,live) atom = ok true

theorem more {T F : Type} {pred : core.ops.function.FnMut F T Bool} {f : F} {x : T} {xs ys : List T} (run : alloc.vec.retainList pred f (x :: xs) = ok ys) :
    ∃ b g zs, pred.call_mut f x = ok (b,g) ∧ alloc.vec.retainList pred g xs = ok zs ∧ ys = if b then x :: zs else zs := by
  rw [alloc.vec.retainList] at run
  obtain ⟨⟨b,g⟩,one,run1⟩ := step run
  obtain ⟨zs,rest,run2⟩ := step run1
  exact ⟨b,g,zs,one,rest,(got run2).symm⟩

open Classical in
/-- `retain` with a test that remembers nothing. -/
theorem still {T F : Type} {pred : core.ops.function.FnMut F T Bool} {f : F} {test : T → Result Bool} (same : ∀ x, pred.call_mut f x = (do let b ← test x; ok (b,f))) :
    ∀ {xs ys : List T}, alloc.vec.retainList pred f xs = ok ys → ys = xs.filter fun x => decide (test x = ok true)
  | [], ys, run => (got run).symm
  | x :: xs, ys, run => by
    obtain ⟨b,g,zs,one,rest,rfl⟩ := more run
    rw [same] at one
    obtain ⟨b',b_,last_⟩ := step one
    obtain ⟨rfl,rfl⟩ : b' = b ∧ f = g := by simpa using got last_
    rw [still same rest]
    cases b' <;> simp [b_]

open Classical in
/-- `retain` with answers that are there already. -/
theorem known {v : alloc.vec.Vec Bool} {test : bald_macho_ids.AtomId → Result Bool} : ∀ {xs ys : List bald_macho_ids.AtomId} {i : Std.Usize},
    List.Forall₂ (fun x b => test x = ok b) xs (v.val.drop i.val) → alloc.vec.retainList keep.closure_1.Insts.CoreOpsFunctionFnMutTupleShared8AtomIdBool (i,v) xs = ok ys →
      ys = xs.filter fun x => decide (test x = ok true)
  | [], ys, i, _, run => (got run).symm
  | x :: xs, ys, i, flags, run => by
    obtain ⟨b,c,zs,one,rest,rfl⟩ := more run
    have one : core.ops.function.FnMut.dropBack keep.closure_1.Insts.CoreOpsFunctionFnMutTupleShared8AtomIdBool.call_mut (i,v) x = ok (b,c) := one
    unfold core.ops.function.FnMut.dropBack at one
    obtain ⟨⟨b1,c1,back⟩,two,one1⟩ := step one
    obtain ⟨j,j_,two1⟩ := step two
    obtain ⟨b2,b2_,two2⟩ := step two1
    obtain ⟨b3,b3_,two3⟩ := step two2
    cases rest_ : v.val.drop i.val with
    | nil => rw [rest_] at flags; cases flags
    | cons b0 others =>
    rw [rest_] at flags
    obtain ⟨first,others_⟩ := List.forall₂_cons.mp flags
    have at_ : v.val[i.val]? = some b0 := by rw [← List.head?_drop,rest_]; rfl
    have less : i.val < v.val.length := (List.getElem?_eq_some_iff.mp at_).1
    have fits := v.property
    obtain ⟨j',p1,p2,p3⟩ := Straight.plusSize i 1#usize (by scalar_tac)
    obtain rfl : j' = j := by
      first
      | exact got (p1.symm.trans j_)
      | exact p2.symm.trans (got j_)
    obtain ⟨k',q1,q2,q3⟩ := Straight.minusSize j' 1#usize (by scalar_tac)
    obtain rfl : k' = b2 := by
      first
      | exact got (q1.symm.trans b2_)
      | exact q2.symm.trans (got b2_)
    obtain rfl : k' = i := UScalar.eq_of_val_eq (by scalar_tac)
    obtain ⟨rfl,tail⟩ := Prod.mk.inj (got two3)
    obtain ⟨rfl,_⟩ := Prod.mk.inj tail
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (got one1)
    have same : b3 = b0 := by
      have := indexed (show Slice.index_usize v.slice k' = ok b3 from b3_)
      exact Option.some.inj (this.symm.trans at_)
    subst same
    rw [known (i := j') (by rw [p3,show (1#usize).val = 1 from rfl,← List.drop_drop,rest_]; exact others_) rest]
    cases b3 <;> simp [first]

theorem differs (o : Option Bool) : core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption core.cmp.PartialEqBool) o (some true) = ok false ↔ o = some true := by
  rw [show core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption core.cmp.PartialEqBool) o (some true) =
    (core.option.PartialEqOption.eq core.cmp.PartialEqBool o (some true) >>= fun b => ok (decide ¬ b = true)) from rfl]
  rcases o with _ | _ | _ <;> simp [core.option.PartialEqOption.eq,core.cmp.impls.PartialEqBool.eq]

/-- **The atoms that stay**: neither debug data nor another section that the linker drops, not folded into another, and live if anything is dead. -/
theorem stays_is {objects : Slice bald_macho_input.MachoObject} {folds : bald_macho_folds.Folds} {live : Option bald_macho_live_state.LiveSections} {atom : bald_macho_ids.AtomId} :
    Stays objects folds live atom ↔ ∃ s, input objects atom = ok s ∧ is_dropped s = ok false ∧ folds atom = none ∧
      ∀ l, live = some l → bald_macho_live_state.LiveSections.get l atom = ok (some true) := by
  unfold Stays keep.closure.Insts.CoreOpsFunctionFnTupleShared11AtomIdBool.call
  constructor
  · intro run
    obtain ⟨s,s_,run1⟩ := step run
    obtain ⟨b,skip,last_⟩ := step run1
    obtain rfl : b = false := by simpa using got last_
    unfold should_skip bald_macho_folds.Folds.contains_key at skip
    obtain ⟨d,d_,skip1⟩ := step skip
    cases d with
    | true => simp at skip1
    | false =>
    simp only [bind_ok] at skip1
    cases here : folds atom with
    | some r => simp [here] at skip1
    | none =>
    refine ⟨s,s_,d_,rfl,?_⟩
    rintro l rfl
    simp only [here,Option.isSome_none,Bool.false_eq_true,ite_false] at skip1
    obtain ⟨o,o_,skip2⟩ := step (show should_skip.closure.Insts.CoreOpsFunctionFnOnceTupleShared3LiveSectionsBool.call_once atom l = ok false from skip1)
    exact o_.trans (congrArg ok ((differs o).mp skip2))
  · rintro ⟨s,s_,d_,here,l_⟩
    have skip : should_skip s folds live atom = ok false := by
      unfold should_skip bald_macho_folds.Folds.contains_key
      simp only [d_,here,bind_ok,Option.isSome_none,Bool.false_eq_true,ite_false]
      cases live with
      | none => rfl
      | some l =>
        show should_skip.closure.Insts.CoreOpsFunctionFnOnceTupleShared3LiveSectionsBool.call_once atom l = ok false
        unfold should_skip.closure.Insts.CoreOpsFunctionFnOnceTupleShared3LiveSectionsBool.call_once
        rw [l_ l rfl]
        exact (bind_ok _ _).trans ((differs _).mpr rfl)
    show (do let ms ← input objects atom; let b ← should_skip ms folds live atom; ok (decide ¬ b = true)) = ok true
    rw [s_]
    refine (bind_ok _ _).trans ?_
    rw [skip]
    exact bind_ok _ _

open Classical in
/-- **`keep` keeps the atoms that stay**, on one thread and on many. -/
theorem keep_is {par : Option bald_par.Par} {objects : Slice bald_macho_input.MachoObject} {folds : bald_macho_folds.Folds} {live : Option bald_macho_live_state.LiveSections}
    {atoms out : alloc.vec.Vec bald_macho_ids.AtomId} (run : keep par objects folds live atoms = ok out) :
    out.val = atoms.val.filter fun atom => decide (Stays objects folds live atom) := by
  have whole {F : Type} {pred : core.ops.function.FnMut F bald_macho_ids.AtomId Bool} {f : F} (run : alloc.vec.Vec.retain pred atoms f = ok out) : alloc.vec.retainList pred f atoms.val = ok out.val := by
    unfold alloc.vec.Vec.retain at run
    obtain ⟨ys,ys_,run1⟩ := step run
    split at run1
    · obtain rfl := got run1; rw [ys_]; exact congrArg ok (alloc.vec.Vec.from_val _ _).symm
    · simp at run1
  unfold keep at run
  cases par with
  | none => exact still (test := keep.closure.Insts.CoreOpsFunctionFnTupleShared11AtomIdBool.call (objects,folds,live)) (fun x => rfl) (whole run)
  | some par =>
  dsimp only at run
  obtain ⟨i,i_,run1⟩ := step run
  obtain ⟨m,m_,run2⟩ := step run1
  obtain ⟨flags,flags_,run3⟩ := step run2
  obtain rfl := got m_
  obtain rfl := got (show ok (_ : rayon.slice.Iter bald_macho_ids.AtomId) = ok i from i_)
  have all := ParFold.each_back (ParLaws.collect_map (ParLaws.gives_iter par atoms.slice) _ _ flags_)
  exact known (v := flags) (i := 0#usize) all (whole run3)

/-- **`zeros_last` only changes the order.** -/
theorem zeros_is {objects : Slice bald_macho_input.MachoObject} {atoms out : Slice bald_macho_ids.AtomId} (there : ∀ atom ∈ atoms.val, ∃ s, input objects atom = ok s)
    (run : zeros_last objects atoms = ok out) : out.val.Perm atoms.val := by
  unfold zeros_last at run
  obtain ⟨_,_,run1⟩ := step run
  obtain ⟨⟨b,_⟩,_,run2⟩ := step run1
  cases b with
  | false => obtain rfl := got run2; rfl
  | true =>
  have total : ∀ atom ∈ atoms.val, ∃ b, zeros_last.closure.Insts.CoreOpsFunctionFnMutTupleShared5AtomIdBool.call_mut objects atom = ok (b,objects) := by
    intro atom m
    obtain ⟨s,s_⟩ := there atom m
    unfold zeros_last.closure.Insts.CoreOpsFunctionFnMutTupleShared5AtomIdBool.call_mut zeros_last.closure.Insts.CoreOpsFunctionFnTupleShared5AtomIdBool.call
    rw [s_]
    simp only [bind_ok]
    split
    · obtain ⟨z,z_⟩ : ∃ z, bald_macho_types.is_zerofill_type s.flags = ok z := by
        unfold bald_macho_types.is_zerofill_type
        simp only [lift,bind_ok]
        split <;> exact ⟨_,rfl⟩
      rw [z_]; exact ⟨z,bind_ok _ _⟩
    · exact ⟨false,bind_ok _ _⟩
  choose! huge huge_ using total
  have order : bald_par.sort.Order (fun x y => do
      let (a,_) ← zeros_last.closure.Insts.CoreOpsFunctionFnMutTupleShared5AtomIdBool.call_mut objects x
      let (c,_) ← zeros_last.closure.Insts.CoreOpsFunctionFnMutTupleShared5AtomIdBool.call_mut objects y
      Bool.Insts.CoreCmpOrd.cmp a c) atoms.val (fun x y => !huge x && huge y) := by
    refine ⟨fun x hx y hy => ?_,fun x hx y hy h => ?_,fun x hx y hy z hz h h' => ?_⟩
    · beta_reduce
      rw [huge_ x hx,huge_ y hy]
      refine ⟨_,(bind_ok _ _).trans (bind_ok _ _),?_⟩
      cases huge x <;> cases huge y <;> decide
    · cases hx : huge x <;> cases hy : huge y <;> simp_all
    · cases hx : huge x <;> cases hy : huge y <;> cases hz : huge z <;> simp_all
  obtain ⟨t,made,t_⟩ := ParLaws.stable_ok order
  unfold alloc.slice.Slice.sort_by_key at run2
  obtain rfl := got (made.symm.trans run2)
  rw [t_]; exact List.mergeSort_perm ..

#print axioms keep_is
#print axioms stays_is
#print axioms zeros_is
end MachoList