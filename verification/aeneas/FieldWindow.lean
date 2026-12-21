import Overlap
import OverflowMode

/-! A relocation of at most ten bytes cannot reach the operand
from ten bytes before it. The machine subtraction clips at zero. -/
open Aeneas Aeneas.Std Result overlap
namespace Wasm.Overlap

abbrev Row := Std.Usize × Std.Usize
abbrev Width := Std.Usize → Option Std.Usize

def valid (rs : List Row) :=
  ∀ r ∈ rs, 1 ≤ r.2.val ∧ r.2.val ≤ 10 ∧ r.1.val + r.2.val ≤ Usize.max

def indexes (rs : List Row) (lookup : Width) :=
  ∀ i n, lookup i = some n ↔ (i,n) ∈ rs

def hits (start stop : Std.Usize) (r : Row) :=
  decide (r.1.val < stop.val ∧ start.val < r.1.val + r.2.val)

def touches (start : Std.Usize) (lookup : Width) (i : Std.Usize) :=
  (lookup i).any fun n => decide (start.val < i.val + n.val)

def lo (start : Std.Usize) := core.num.Usize.saturating_sub start 9#usize

theorem origin (start : Std.Usize) : (lo start).val = start.val - 9 := by
  change (BitVec.ofNat UScalarTy.Usize.numBits (max 0 (start.val - 9))).toNat = _
  have valid : start.val < 2^UScalarTy.Usize.numBits := start.bv.isLt
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.max_eq_right (by omega)]

theorem bound (start stop : Std.Usize) (small : stop.val ≤ start.val + 5) :
    stop.val - (lo start).val ≤ 14 := by rw [origin]; omega

theorem covered (rs : List Row) (start stop : Std.Usize) (ok : valid rs) (r : Row)
    (inRows : r ∈ rs) (overlap : hits start stop r) :
    (lo start).val ≤ r.1.val ∧ r.1.val < stop.val := by
  have width := (ok r inRows).2.1
  unfold hits at overlap
  simp only [decide_eq_true_eq] at overlap
  rw [origin]
  omega

theorem entries (xs : List Std.Usize) (start stop : Std.Usize)
    (values : xs.map UScalar.val = List.range' (lo start).val (stop.val - (lo start).val))
    (x : Std.Usize) : x ∈ xs ↔ (lo start).val ≤ x.val ∧ x.val < stop.val := by
  have eq : x ∈ xs ↔ x.val ∈ xs.map UScalar.val := by
    rw [List.mem_map]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,e⟩ => UScalar.eq_of_val_eq e ▸ h⟩
  rw [eq,values,List.mem_range']
  constructor
  · rintro ⟨i,h,e⟩
    omega
  · intro h
    exact ⟨x.val - (lo start).val,by omega,by omega⟩

#print axioms origin
#print axioms bound
#print axioms covered
#print axioms entries
end Wasm.Overlap
