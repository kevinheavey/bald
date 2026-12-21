import LinkBatchRead

/-! Route repeated input references through a single resolution entry.
The first eligible symbol with the same key and weak binding supplies
the normalized global ID. Its number can differ from the input index. -/
open Aeneas Aeneas.Std Relr.Extracted.Reader Relr.Elf Relr.Elf.Objects LinkObjects
namespace LinkReference.Batch
set_option maxHeartbeats 2000000

private def slots (f : FileInfo) : List Std.U32 :=
  (List.range (count f)).map (scalar (ty := .U32))

private def eligible (idx : Nat) (f : FileInfo) (key : Option Nat × Bool) (m : Std.U32) :=
  decide (firstNonlocal f ≤ m.val) && symbolAt idx f m.val == key

def representative (idx : Nat) (f : FileInfo) (n : Std.U32) :=
  if n.val < firstNonlocal f then n else
    ((slots f).find? (eligible idx f (symbolAt idx f n.val))).getD n

variable {idx : Nat} {f : FileInfo} {n m : Std.U32}

private theorem present (idx : Nat) (inside : n.val < count f)
    (gl : firstNonlocal f ≤ n.val) :
    ∃ i, (slots f).find? (eligible idx f (symbolAt idx f n.val)) = some i := by
  have same : (scalar n.val : Std.U32) = n := by
    apply UScalar.eq_of_val_eq
    change (BitVec.ofNat 32 n.val).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by scalar_tac)]
  have mem : n ∈ slots f := List.mem_map.mpr ⟨_,List.mem_range.mpr inside,same⟩
  cases h : (slots f).find? (eligible idx f (symbolAt idx f n.val)) with
  | some a => exact ⟨a,rfl⟩
  | none =>
    have bad := List.find?_eq_none.mp h n mem
    simp [eligible,gl] at bad

theorem route (idx : Nat) (inside : n.val < count f) (gl : firstNonlocal f ≤ n.val) :
    let m := representative idx f n
    firstNonlocal f ≤ m.val ∧ m.val < count f ∧ symbolAt idx f m.val = symbolAt idx f n.val := by
  obtain ⟨i,hit⟩ := present idx inside gl
  simp only [representative,ite_eq_right (Nat.not_lt_of_ge gl),hit,Option.getD_some]
  have e := List.find?_some hit
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  refine ⟨e.1,?_,e.2⟩
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
  change (BitVec.ofNat 32 j).toNat < _
  rw [BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (List.mem_range.mp hj)

theorem coalesce (inside : n.val < count f) (gl : firstNonlocal f ≤ n.val)
    (gm : firstNonlocal f ≤ m.val) (same : symbolAt idx f n.val = symbolAt idx f m.val) :
    representative idx f n = representative idx f m := by
  obtain ⟨i,hit⟩ := present idx inside gl
  simp [representative,Nat.not_lt_of_ge gl,Nat.not_lt_of_ge gm,← same,hit]

end LinkReference.Batch
