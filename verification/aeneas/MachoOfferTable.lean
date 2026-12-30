import MachoExports
import MachoAliasChains
import PartialLoop

/-! Bald's tables by name, for the exports that aliases add. -/
open Aeneas Aeneas.Std Result bald_macho_exports
open PartialLoop (bound)
namespace MachoOfferTable
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

abbrev Name := Slice Std.U8
abbrev Export := bald_macho_dyld.Export

instance : DecidableEq Name := fun a b => decidable_of_iff (a.val = b.val) (Slice.eq_iff a b).symm

private theorem same {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

/-- What a table has for a name. -/
def find {V : Type} (m : std.collections.hash.map.HashMap Name V) (k : Name) : Option V := (m.entries.find? fun e => decide (k = e.1)).map (·.2)

theorem compare (a b : Name) : (Slice.Insts.CoreCmpEq core.cmp.EqU8).partialEqInst.eq a b = ok (decide (a = b)) := by
  have same_text : (a.val.map UScalar.val == b.val.map UScalar.val) = decide (a = b) := by
    have inj := (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) : Function.Injective (List.map (UScalar.val (ty := .U8))))
    rw [Bool.eq_iff_iff]; simp [inj.eq_iff,Slice.eq_iff]
  simp [Slice.Insts.CoreCmpEq,Slice.Insts.CoreCmpPartialEqSlice,core.slice.cmp.PartialEqSlice.eq_u8,same_text,core.cmp.EqU8]

theorem plainly (a b : Name) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := compare a b

theorem compare' (a b : Name) : (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)).partialEqInst.eq a b = ok (decide (a = b)) := compare a b

private theorem searched {V : Type} (k : Name) : ∀ es : List (Name × V),
    std.collections.hash.map.search (Shared0T.Insts.CoreBorrowBorrow Name) (Slice.Insts.CoreCmpEq core.cmp.EqU8) k es =
      ok ((es.find? fun e => decide (k = e.1)).map (·.2))
  | [] => rfl
  | e :: es => by
    rw [std.collections.hash.map.search,searched k es]
    simp only [Shared0T.Insts.CoreBorrowBorrow,Shared0T.Insts.CoreBorrowBorrow.borrow,bind_ok,bind_tc_ok,plainly]
    by_cases h : k = e.1 <;> simp [h]

theorem get_is {V : Type} (m : std.collections.hash.map.HashMap Name V) (k : Name) :
    std.collections.hash.map.HashMap.get (Shared0T.Insts.CoreBorrowBorrow Name) (Slice.Insts.CoreCmpEq core.cmp.EqU8) m k = ok (find m k) := searched k _

private theorem searched' {V : Type} (k : Name) : ∀ es : List (Name × V),
    std.collections.hash.map.search (core.borrow.Borrow.Blanket Name) (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) k es =
      ok ((es.find? fun e => decide (k = e.1)).map (·.2))
  | [] => rfl
  | e :: es => by
    rw [std.collections.hash.map.search,searched' k es]
    simp only [core.borrow.Borrow.Blanket,core.borrow.Borrow.Blanket.borrow,Shared0A.Insts.CoreCmpEq,core.cmp.PartialEqShared,core.cmp.impls.PartialEqShared.eq,
      bind_ok,bind_tc_ok,plainly]
    by_cases h : k = e.1 <;> simp [h]

/-- The entries without those of a name. -/
private theorem without {V : Type} (k : Name) (test : Name → Name → Result Bool) (law : ∀ a, test k a = ok (decide (k = a))) (es : List (Name × V)) :
    es.foldrM (fun e es => do let b ← test k e.1; ok (if b then es else e :: es)) [] = ok (es.filter fun e => decide (k ≠ e.1)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldrM_cons,ih]
    simp only [bind_ok,bind_tc_ok,law]
    by_cases h : k = e.1 <;> simp [h]

theorem find_without {V : Type} (k x : Name) (es : List (Name × V)) : find ⟨es.filter fun e => decide (k ≠ e.1)⟩ x = if x = k then none else find ⟨es⟩ x := by
  unfold find
  induction es with
  | nil => simp
  | cons e es ih =>
    by_cases h : k = e.1
    · rw [List.filter_cons_of_neg (by simp [h]),ih]
      by_cases g : x = k
      · simp [g]
      · rw [ite_eq_right g,ite_eq_right g,List.find?_cons_of_neg (by simp [← h,g])]
    · rw [List.filter_cons_of_pos (by simp [h])]
      by_cases g : x = e.1
      · rw [List.find?_cons_of_pos (by simp [g]),List.find?_cons_of_pos (by simp [g]),ite_eq_right (fun j => h (j.symm.trans g))]
      · rw [List.find?_cons_of_neg (by simp [g]),List.find?_cons_of_neg (by simp [g]),ih]

theorem insert_is {V : Type} {H S : Type} {hash : core.hash.Hash Name} {build : core.hash.BuildHasher S H} (m : std.collections.hash.map.HashMap Name V) (k : Name) (v : V) :
    ∃ old m', std.collections.hash.map.HashMap.insert (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) hash build m k v = ok (old,m') ∧
      find m' = Function.update (find m) k (some v) := by
  have run : std.collections.hash.map.HashMap.insert (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) hash build m k v =
      ok (find m k,⟨(k,v) :: m.entries.filter fun e => decide (k ≠ e.1)⟩) := by
    unfold std.collections.hash.map.HashMap.insert
    rw [searched',without k _ (compare' k)]
    simp [find]
  refine ⟨_,_,run,?_⟩
  funext x
  by_cases g : x = k
  · subst g; simp [find]
  · rw [Function.update_of_ne g]
    have := find_without k x m.entries
    rw [ite_eq_right g] at this
    rw [← this]
    simp [find,g]

theorem remove_is {V : Type} {H S : Type} {hash : core.hash.Hash Name} {hash' : core.hash.Hash Name} {build : core.hash.BuildHasher S H}
    (m : std.collections.hash.map.HashMap Name V) (k : Name) :
    ∃ m', std.collections.hash.map.HashMap.remove (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) hash build (Shared0T.Insts.CoreBorrowBorrow Name)
        hash' (Slice.Insts.CoreCmpEq core.cmp.EqU8) m k = ok (find m k,m') ∧ find m' = Function.update (find m) k none := by
  have run : std.collections.hash.map.HashMap.remove (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) hash build (Shared0T.Insts.CoreBorrowBorrow Name)
        hash' (Slice.Insts.CoreCmpEq core.cmp.EqU8) m k = ok (find m k,⟨m.entries.filter fun e => decide (k ≠ e.1)⟩) := by
    unfold std.collections.hash.map.HashMap.remove
    rw [searched]
    simp only [bind_ok,bind_tc_ok,Shared0T.Insts.CoreBorrowBorrow,Shared0T.Insts.CoreBorrowBorrow.borrow]
    have := without k _ (compare k) m.entries
    simp only [bind_ok,bind_tc_ok] at this ⊢
    rw [this]
    simp [find]
  refine ⟨_,run,?_⟩
  funext x
  rw [find_without]
  by_cases g : x = k
  · subst g; simp
  · rw [ite_eq_right g,Function.update_of_ne g]

/-! ## Aliases that wait -/

/-- Those that wait for a name, by their places. -/
def parked (w : Parked) (r : Name) : List Nat := ((find w r).map fun v => v.val.map (·.val)).getD []

def waits : bald_macho_aliases.settle.Waiting Parked Name :=
  ⟨Parked.Insts.Bald_macho_aliasesSettleWaitingSharedASliceU8.wait,Parked.Insts.Bald_macho_aliasesSettleWaitingSharedASliceU8.resume⟩

private theorem added {v : alloc.vec.Vec Std.Usize} {i : Std.Usize} (room : v.val.length < Std.Usize.max) :
    ∃ w, alloc.vec.Vec.push v i = ok w ∧ w.val = v.val++[i] := by
  obtain ⟨w,run,is⟩ := Straight.result (alloc.vec.Vec.push_spec v i room)
  exact ⟨w,run,is⟩

theorem parks : MachoAliasChains.Parks waits parked := by
  constructor
  · intro w r i room
    obtain ⟨e,put,enter,own,after⟩ := std.collections.hash.map.HashMap.entry_or_insert.spec (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) w r
      (alloc.vec.Vec.new Std.Usize) (compare' r)
    have have_ : parked w r = (((w.entries.find? fun e => decide (r = e.1)).map Prod.snd).getD (alloc.vec.Vec.new Std.Usize)).val.map (·.val) := by
      unfold parked find
      cases w.entries.find? fun e => decide (r = e.1) <;> simp
    rw [have_,List.length_map] at room
    obtain ⟨v,push,is⟩ := added (i := i) room
    refine ⟨⟨(put v).entries⟩,?_,?_⟩
    · simp only [waits]
      unfold Parked.Insts.Bald_macho_aliasesSettleWaitingSharedASliceU8.wait std.collections.hash.map.EntryAKVGlobal.or_default
      rw [enter]
      simp only [bind_ok,bind_tc_ok,uncurry_apply_pair,alloc.vec.Vec.Insts.CoreDefaultDefault,alloc.vec.Vec.Insts.CoreDefaultDefault.default,own,push]
    · funext x
      have := after v x
      unfold parked find
      rw [this]
      by_cases g : x = r
      · subst g
        rw [Function.update_self,ite_eq_left rfl]
        have h := have_
        unfold parked find at h
        rw [h]
        simp [is]
      · rw [ite_eq_right g,Function.update_of_ne g]
  · intro w n q room
    obtain ⟨w',run,is⟩ := remove_is (hash := Shared0T.Insts.CoreHashHash (Slice.Insts.CoreHashHash (U8.Insts.CoreHashHash (σ := σ))))
      (hash' := Slice.Insts.CoreHashHash (U8.Insts.CoreHashHash (σ := σ))) (build := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (σ := σ)) w n
    simp only [waits]
    unfold Parked.Insts.Bald_macho_aliasesSettleWaitingSharedASliceU8.resume
    rw [run]
    simp only [bind_ok,bind_tc_ok,uncurry_apply_pair]
    have rest : parked w' = Function.update (parked w) n [] := by
      funext x
      unfold parked
      rw [is]
      by_cases g : x = n
      · subst g; simp
      · rw [Function.update_of_ne g,Function.update_of_ne g]
    cases at_ : find w n with
    | none => exact ⟨w',q,rfl,rest,by simp [parked,at_]⟩
    | some v =>
      have have_ : parked w n = v.val.map (·.val) := by simp [parked,at_]
      rw [have_,List.length_map] at room
      obtain ⟨q',more,is⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneUsize q (alloc.vec.Vec.deref v) (fun _ _ => rfl) (by simpa [alloc.vec.Vec.deref] using room))
      refine ⟨w',q',?_,rest,?_⟩
      · simp only [more,bind_ok,bind_tc_ok]
      · rw [is,have_,List.map_append]; simp [alloc.vec.Vec.deref]
#print axioms parks
end MachoOfferTable
