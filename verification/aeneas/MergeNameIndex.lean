import LayoutBinMergeNames
import PartialLoop
import Straight

/-! `NameIndex::find`: the names of a merge pass have numbers, and a name that is not among them gets the next one. The first 16 are compared
one by one, and only the others are in the map. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
open std.collections.hash.map (HashMap)
namespace bald_layout_bin_merge_names
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- A name and the identity of its MBIND group. -/
abbrev Key := Std.U32 × Slice Std.U8

noncomputable instance : DecidableEq Key := Classical.typeDecidableEq _

theorem same_key (a b : Key) :
    (Pair.Insts.CoreCmpEq core.cmp.EqU32 (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8))).partialEqInst.eq a b = ok (decide (a = b)) := by
  obtain ⟨i,x⟩ := a
  obtain ⟨j,y⟩ := b
  change (do let same ← core.cmp.PartialEqU32.eq i j
             if same then core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 x y else ok false) = _
  obtain ⟨r,run,is⟩ := Straight.result (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 x y (fun x y => by simp [core.cmp.PartialEqU8]))
  have bytes : r = decide (x = y) := by rw [Bool.eq_iff_iff,is,decide_eq_true_eq]
  rw [run,bytes]
  by_cases h : i = j <;> by_cases k : x = y <;> simp [h,k,core.cmp.PartialEqU32]

/-- What the map says about a name. -/
noncomputable def numberOf (m : NameIndex) (k : Key) : Option Std.Usize := (m.entries.find? fun e => decide (k = e.1)).map (·.2)

/-- The names have different numbers, and the map has those from 16 on. -/
structure Indexed (m : NameIndex) (keys : List Key) : Prop where
  known : ∀ k v, numberOf m k = some v → keys[v.val]? = some k
  has : ∀ (i : Nat) (k : Key), 16 ≤ i → keys[i]? = some k → ∃ v, numberOf m k = some v
  apart : keys.Nodup

theorem indexed_empty : Indexed ⟨[]⟩ [] := ⟨fun k v h => by simp [numberOf] at h,fun i k _ h => by simp at h,List.nodup_nil⟩

theorem find_sound {T : Type} (inst : core.ops.function.Fn T Std.Usize Key) (m : NameIndex) (group : T) (key : Key) {keys : List Key} (h : Indexed m keys)
    (len : Std.Usize) (long : len.val = keys.length) (each : ∀ (i : Std.Usize) (k : Key), keys[i.val]? = some k → inst.call group i = ok k) :
    Gives (NameIndex.find inst m len group key) fun r => (keys[r.1.val]? = some key ∧ Indexed r.2 keys) ∨
      (r.1.val = keys.length ∧ Indexed r.2 (keys ++ [key])) := by
  obtain ⟨mbind,«name»⟩ := key
  unfold NameIndex.find
  dsimp only
  have sixteen : LINEAR.val = 16 := by unfold LINEAR; rfl
  have low : (core.cmp.impls.OrdUsize.min len LINEAR).val = min len.val 16 := by
    simp only [core.cmp.impls.OrdUsize.min]; split <;> scalar_tac
  simp only [lift,bind_ok]
  generalize core.cmp.impls.OrdUsize.min len LINEAR = bound at low ⊢
  obtain ⟨xs,yields,places⟩ := Aeneas.Std.core.iter.traits.iterator.Iterator.Yields.range 0#usize bound
  have places : xs.map UScalar.val = List.range bound.val := by rw [places,List.range_eq_range']; simp
  obtain ⟨j,run,_⟩ := yields.find (NameIndex.find.closure.Insts.CoreOpsFunctionFnMutTupleShared4UsizeBool inst) (group,mbind,«name»)
    (fun x => decide (keys[x.val]? = some (mbind,«name»))) (fun x mx => by
      have lt : x.val < keys.length := by
        have := List.mem_map_of_mem (f := UScalar.val) mx
        rw [places,List.mem_range] at this
        omega
      obtain ⟨k,here⟩ : ∃ k, keys[x.val]? = some k := ⟨_,List.getElem?_eq_getElem lt⟩
      show NameIndex.find.closure.Insts.CoreOpsFunctionFnMutTupleShared4UsizeBool.call_mut inst (group,mbind,«name») x = _
      unfold NameIndex.find.closure.Insts.CoreOpsFunctionFnMutTupleShared4UsizeBool.call_mut
      change (do let (i1,s1) ← inst.call group x
                 if i1 = mbind then do let b ← same_name s1 «name»; ok (b,group,mbind,«name») else ok (false,group,mbind,«name»)) = _
      rw [show inst.call group x = ok k from each x k here,here]
      obtain ⟨a,b⟩ := k
      refine (bind_ok (a,b) _).trans ?_
      change (if a = mbind then do let b ← ok (decide (b.val = «name».val)); ok (b,(group,mbind,«name»)) else ok (false,(group,mbind,«name»))) = _
      have same : (b.val = «name».val) ↔ (b = «name») := ⟨Slice.ext _ _,congrArg _⟩
      split
      · rename_i one
        refine (bind_ok _ _).trans ?_
        refine congrArg ok (Prod.ext ?_ rfl)
        rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,same]
        simp [one]
      · rename_i one
        refine congrArg ok (Prod.ext ?_ rfl)
        rw [Bool.eq_iff_iff,decide_eq_true_eq]
        simp [one])
  refine Gives.step fun r ran => ?_
  obtain rfl := (show (_,_) = r by simpa using run.symm.trans ran)
  -- The first names were all compared.
  have compared (none_ : xs.find? (fun x => decide (keys[x.val]? = some (mbind,«name»))) = none) (i : Nat) (lt : i < bound.val) : keys[i]? ≠ some (mbind,«name») := by
    intro here
    have : i ∈ xs.map UScalar.val := by rw [places]; exact List.mem_range.mpr lt
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp this
    have := List.find?_eq_none.mp none_ x mx
    simp [here] at this
  -- A name behind the others.
  have behind (m' : NameIndex) (new : ∀ k, numberOf m' k = if k = (mbind,«name») ∧ 16 ≤ keys.length then some len else numberOf m k)
      (fresh : (mbind,«name») ∉ keys) : Indexed m' (keys ++ [(mbind,«name»)]) := by
    refine ⟨fun k v is => ?_,fun i k ge here => ?_,?_⟩
    · rw [new] at is
      split at is
      · rename_i both
        cases is
        rw [long,both.1]
        simp
      · have := h.known k v is
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp this).1]
        exact this
    · rw [new]
      split
      · exact ⟨_,rfl⟩
      · rename_i no
        by_cases old : i < keys.length
        · rw [List.getElem?_append_left old] at here
          exact h.has i k ge here
        · rw [List.getElem?_append_right (by omega)] at here
          have eq : i - keys.length = 0 := by
            by_contra ne
            rw [List.getElem?_eq_none (by simp; omega)] at here
            cases here
          rw [eq] at here
          have := Option.some.inj here
          exact absurd ⟨this.symm,by omega⟩ no
    · rw [List.nodup_append]
      refine ⟨h.apart,by simp,fun a ma b mb eq => ?_⟩
      simp only [List.mem_singleton] at mb
      rw [eq,mb] at ma
      exact fresh ma
  generalize found : xs.find? (fun x => decide (keys[x.val]? = some (mbind,«name»))) = o at compared ⊢
  cases o with
  | some x =>
    exact Gives.ret (.inl ⟨by simpa using List.find?_some found,h⟩)
  | none =>
    change Gives (ite _ _ _) _
    split
    · rename_i few
      have few : len.val < 16 := by have : len.val < LINEAR.val := few; omega
      refine Gives.ret (.inr ⟨long,behind m (fun k => ?_) fun mem => ?_⟩)
      · rw [ite_eq_right (by omega)]
      · obtain ⟨i,here⟩ := List.mem_iff_getElem?.mp mem
        have := (List.getElem?_eq_some_iff.mp here).1
        exact compared rfl i (by omega) here
    · rename_i many
      have many : 16 ≤ len.val := by have : ¬ len.val < LINEAR.val := many; omega
      obtain ⟨e,put,entry,insert,after⟩ := std.collections.hash.map.HashMap.entry_or_insert.spec _ m (mbind,«name») len (same_key (mbind,«name»))
      rw [entry]
      simp only [bind_ok]
      have after (w : Std.Usize) (k : Key) : numberOf ⟨(put w).entries⟩ k = if k = (mbind,«name») then some w else numberOf m k := after w k
      refine Gives.step fun r ran => ?_
      have insert : e.or_insert len = ok ((numberOf m (mbind,«name»)).getD len,put) := insert
      obtain rfl := (show (_,_) = r by simpa using insert.symm.trans ran)
      refine Gives.ret ?_
      cases old : numberOf m (mbind,«name») with
      | some v =>
        refine .inl ⟨h.known _ _ old,?_⟩
        have same (k : Key) : numberOf ⟨(put v).entries⟩ k = numberOf m k := by
          rw [after]; split
          · rename_i eq; rw [eq,old]
          · rfl
        exact ⟨fun k v' is => h.known k v' (by rw [← same]; exact is),fun i k ge here => by obtain ⟨v',is⟩ := h.has i k ge here; exact ⟨v',(same k).trans is⟩,h.apart⟩
      | none =>
        refine .inr ⟨long,behind _ (fun k => ?_) fun mem => ?_⟩
        · show numberOf ⟨(put len).entries⟩ k = _
          rw [after]
          by_cases eq : k = (mbind,«name»)
          · rw [ite_eq_left eq,ite_eq_left ⟨eq,by omega⟩]
          · rw [ite_eq_right eq,ite_eq_right (fun both => eq both.1)]
        · obtain ⟨i,here⟩ := List.mem_iff_getElem?.mp mem
          by_cases lt : i < 16
          · have := (List.getElem?_eq_some_iff.mp here).1
            exact compared rfl i (by omega) here
          · obtain ⟨v,is⟩ := h.has i _ (by omega) here
            rw [old] at is; cases is

#print axioms same_key
#print axioms find_sound
end bald_layout_bin_merge_names
