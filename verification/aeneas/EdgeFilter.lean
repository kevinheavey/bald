import GcMark
import Straight
import Mathlib.Data.Set.Insert

/-! GC's scan drops an edge if a small table says that the section already has it. The table
forgets edges, but it never takes a new one for an old one. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_section_scan
namespace EdgeFilterProofs
set_option linter.unusedSimpArgs false

/-- The place of an edge in the table: the top five bits of a product. -/
def slot (e : Std.U32) : Nat := (e.val * 11400714819323198485 % 2^64) / 2^59

private theorem slot_exact (e : Std.U32) : ∃ i, EdgeFilter.slot e = ok i ∧ i.val = slot e ∧ i.val < 32 := by
  have shift := Straight.shr (core.num.U64.wrapping_mul (UScalar.cast .U64 e) 11400714819323198485#u64) 59#i32 (by decide)
  have wraps := Straight.shrU64 (core.num.U64.wrapping_mul (UScalar.cast .U64 e) 11400714819323198485#u64) 59#i32 (by decide)
  have value : (⟨(core.num.U64.wrapping_mul (UScalar.cast .U64 e) 11400714819323198485#u64).bv >>> 59⟩ : Std.U64).val = slot e := by
    change ((core.num.U64.wrapping_mul (UScalar.cast .U64 e) 11400714819323198485#u64).bv >>> 59).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    change (core.num.U64.wrapping_mul (UScalar.cast .U64 e) 11400714819323198485#u64).val / 2^59 = _
    rw [core.num.U64.wrapping_mul_val_eq]
    have same : (UScalar.cast .U64 e : Std.U64).val = e.val := by simp
    rw [same,show UScalar.size .U64 = 2^64 by simp only [UScalar.size,UScalarTy.numBits]]
    rfl
  have small : slot e < 32 := by unfold slot; omega
  refine ⟨UScalar.cast .Usize (⟨(core.num.U64.wrapping_mul (UScalar.cast .U64 e) 11400714819323198485#u64).bv >>> 59⟩ : Std.U64),?_,?_⟩
  · unfold EdgeFilter.slot
    simp only [lift,bind_ok,shift,wraps]
    rfl
  · have : (UScalar.cast .Usize (⟨(core.num.U64.wrapping_mul (UScalar.cast .U64 e) 11400714819323198485#u64).bv >>> 59⟩ : Std.U64) : Std.Usize).val = slot e := by
      rw [UScalar.cast_val_eq,value]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small (Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide)
        (by change 32 ≤ System.Platform.numBits; have := System.Platform.numBits_eq; omega) : 2^32 ≤ _)))
    exact ⟨this,this ▸ small⟩

/-- Every entry that the filter could match was inserted before. -/
def Holds (seen : Set Std.U32) : EdgeFilter → Prop
  | .Pair last => ∀ e, last = some e → e ∈ seen
  | .Table keys => ∀ i (h : i < keys.val.length), slot keys.val[i] = i → keys.val[i] ∈ seen

theorem starts_empty (n : Std.Usize) : ∃ f, EdgeFilter.new n = ok f ∧ Holds ∅ f := by
  unfold EdgeFilter.new
  by_cases few : n ≤ 2#usize
  · exact ⟨.Pair none,by simp [few],by simp [Holds]⟩
  · obtain ⟨i,place,is,-⟩ := slot_exact 0#u32
    have zero : i.val = 0 := by rw [is]; decide
    obtain ⟨keys,store,keys_is⟩ := Straight.result (Array.update_spec (Array.repeat 32#usize 0#u32) i 1#u32 (by simp [zero]))
    have val : keys.val = (List.replicate 32 0#u32).set 0 1#u32 := by rw [keys_is]; simp [zero,Array.repeat]
    refine ⟨.Table keys,by simp only [few,ite_false,place,bind_ok,store],?_⟩
    intro j hj home
    exfalso
    have size : j < 32 := by simpa [val] using hj
    by_cases first : j = 0
    · subst first
      have : keys.val[0] = 1#u32 := by simp only [val,List.getElem_set,ite_true]
      rw [this] at home
      exact absurd home (by decide)
    · have : keys.val[j] = 0#u32 := by
        simp only [val,List.getElem_set,Ne.symm first,ite_false,List.getElem_replicate]
      rw [this] at home
      exact first (home.symm.trans (by decide))

/-- An edge that the filter drops is one that the section already has. -/
theorem keeps_edges (f : EdgeFilter) (seen : Set Std.U32) (h : Holds seen f) (e : Std.U32) :
    ∃ new f', EdgeFilter.insert f e = ok (new,f') ∧ Holds (insert e seen) f' ∧ (new = false → e ∈ seen) := by
  cases f with
  | Pair last =>
    refine ⟨decide (last ≠ some e),.Pair (some e),?_,by simp [Holds],?_⟩
    · cases last <;> simp [EdgeFilter.insert,core.option.Option.replace,core.cmp.PartialEq.ne.trait_default,
        core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq,bald_gc_edges.GcEdge.Insts.CoreCmpPartialEqGcEdge,
        bald_gc_edges.GcEdge.Insts.CoreCmpPartialEqGcEdge.eq]
      exact UScalar.eq_equiv _ _
    · intro old
      exact h e (by simpa using old)
  | Table keys =>
    obtain ⟨i,place,is,small⟩ := slot_exact e
    have size : keys.val.length = 32 := keys.property
    obtain ⟨⟨key,back⟩,take,key_is,back_is⟩ := Straight.result (Array.index_mut_usize_spec keys i (by simpa [size] using small))
    have here : i.val < keys.val.length := by omega
    have run : EdgeFilter.insert (.Table keys) e = if key = e then ok (false,.Table (back key)) else ok (true,.Table (back e)) := by
      simp only [EdgeFilter.insert,bald_gc_edges.GcEdge.word,bind_ok,place,take,uncurry,
        bald_gc_edges.GcEdge.Insts.CoreCmpPartialEqGcEdge.eq,decide_eq_true_eq]
    have stays (x : Std.U32) (seen' : Set Std.U32) (grows : seen ⊆ seen') (new : slot x = i.val → x ∈ seen') :
        Holds seen' (.Table (back x)) := by
      intro j hj home
      have val : (back x).val = keys.val.set i.val x := by rw [back_is]; simp
      simp only [val,List.getElem_set] at home ⊢
      split
      · rename_i same
        exact new (by simpa [same] using home)
      · rename_i other
        simp only [other,ite_false] at home
        exact grows (h j (by simpa [val] using hj) home)
    by_cases same : key = e
    · have old : e ∈ seen := by
        have := h i.val here (by rw [← key_is,same,is])
        rwa [← key_is,same] at this
      exact ⟨false,_,by rw [run,ite_eq_left same],stays key _ (Set.subset_insert _ _) (fun _ => .inl same),fun _ => old⟩
    · exact ⟨true,_,by rw [run,ite_eq_right same],stays e _ (Set.subset_insert _ _) (fun _ => .inl rfl),by simp⟩

#print axioms starts_empty
#print axioms keeps_edges
end EdgeFilterProofs
