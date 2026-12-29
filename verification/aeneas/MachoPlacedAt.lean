import Straight
import MachoLoh

/-! What the table of placements has for the sections of an object. -/
open Aeneas Aeneas.Std Result bald_macho_loh
namespace MachoPlacedAt
-- Some steps below are needed in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

private theorem wide (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]; scalar_tac

/-- Row `r` of a table goes from `a` to `b` in its entries. -/
structure Row {T : Type} (t : bald_ragged_table.RaggedTable T) (r a b : Nat) : Prop where
  first : ∃ x, t.starts.val[r]? = some x ∧ x.val = a
  last : ∃ x, t.starts.val[r+1]? = some x ∧ x.val = b
  order : a ≤ b
  inside : b ≤ t.entries.val.length

theorem row_get {T : Type} {t : bald_ragged_table.RaggedTable T} {r : Std.Usize} {a b : Nat} (row : Row t r.val a b) :
    ∃ s, bald_ragged_table.RaggedTable.get t r = ok (some s) ∧ s.val = (t.entries.val.drop a).take (b-a) := by
  obtain ⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,order,inside⟩ := row
  have more := (List.getElem?_eq_some_iff.mp hy).1
  have top : t.starts.val.length ≤ Std.Usize.max := t.starts.property
  obtain ⟨n,add,wrap,n_is⟩ := Straight.plusSize r 1#usize (by change r.val+1 ≤ _; omega)
  have n_is : n.val = r.val+1 := n_is
  have at_ : ∀ {i : Std.Usize} {z}, t.starts.val[i.val]? = some z → Slice.index_usize t.starts i = ok z := fun h => by
    simp only [Slice.index_usize,Slice.getElem?_Usize_eq,h]
  have count : r < core.num.Usize.saturating_sub (Slice.len t.starts) 1#usize := by
    change r.val < (core.num.Usize.saturating_sub (Slice.len t.starts) 1#usize).val
    have : (core.num.Usize.saturating_sub (Slice.len t.starts) 1#usize).val = t.starts.val.length-1 := by
      change (BitVec.ofNat _ (Max.max 0 (t.starts.val.length-1))).toNat = _
      rw [BitVec.toNat_ofNat,Nat.zero_max,Nat.mod_eq_of_lt]
      have : Std.Usize.max < 2^System.Platform.numBits := by simp [Std.Usize.max,Std.Usize.numBits]
      change _ < 2^System.Platform.numBits; omega
    omega
  have cut : ∃ s, alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) t.entries ⟨x,y⟩ = ok s ∧
      s.val = (t.entries.val.drop x.val).take (y.val-x.val) := by
    refine ⟨.from (t.entries.val.slice x.val y.val) (by have := t.entries.property; scalar_tac),?_,by simp [List.slice]⟩
    simp only [alloc.vec.Vec.index,core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.index]
    exact ite_eq_left ⟨order,inside⟩
  obtain ⟨s,cut,s_is⟩ := cut
  refine ⟨s,?_,s_is⟩
  simp only [bald_ragged_table.RaggedTable.get,bald_ragged_table.RaggedTable.row_count,bald_ragged_table.RaggedTable.row,lift,bind_ok,count,
    ite_true,at_ hx,add,wrap,at_ (n_is ▸ hy),cut]

theorem placement_get {t : bald_macho_core.MachoPlacements} {o : bald_macho_ids.ObjectId} {a b : Nat} (row : Row t.entries o.val a b)
    (k : bald_macho_ids.InputSectionId) : bald_macho_core.MachoPlacements.get t ⟨o,k⟩ = ok ((t.entries.entries.val.drop a).take (b-a))[k.val]?.join := by
  obtain ⟨s,run,is⟩ := row_get (r := UScalar.cast .Usize o) (by rw [wide]; exact row)
  simp only [bald_macho_core.MachoPlacements.get,bald_macho_ids.AtomId.impl.object,bald_macho_ids.ObjectId.index,bald_macho_ids.AtomId.impl.section,
    bald_macho_ids.InputSectionId.index,bind_ok,lift,run,core.option.Try.branch,core.slice.Slice.get,Slice.getElem?_Usize_eq,wide]
  rw [is]
  rcases ((t.entries.entries.val.drop a).take (b-a))[k.val]? with _ | _ | _ <;>
    simp [core.option.Option.copied,core.option.OptionOption.flatten,core.option.Option.Insts.CoreMarkerCopy,
      bald_macho_core.Placement.Insts.CoreMarkerCopy]

#print axioms placement_get
end MachoPlacedAt
