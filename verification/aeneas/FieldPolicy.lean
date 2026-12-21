import FieldScan
import Mathlib.Data.List.Dedup

/-! Compare the count test to distinctness of relocation starts.
A duplicated offset drops the whole table back to the linear scan. -/
open Aeneas Aeneas.Std Result overlap
namespace Wasm.Overlap

theorem counts (rows keys : Std.Usize) :
    use_index rows keys = ok (decide (128 < rows.val ∧ keys.val = rows.val)) := by
  by_cases many : 128 < rows.val <;> simp [use_index,many]
  exact ⟨fun h => congrArg UScalar.val h,UScalar.eq_of_val_eq⟩

theorem policy (rs : List Row) (rows keys : Std.Usize)
    (n : rows.val = rs.length) (k : keys.val = (rs.map Prod.fst).dedup.length) :
    use_index rows keys = ok (decide (128 < rs.length ∧ (rs.map Prod.fst).Nodup)) := by
  rw [counts]
  have eq : keys.val = rows.val ↔ (rs.map Prod.fst).Nodup := by
    rw [n,k,List.nodup_iff_length_dedup_eq,List.length_map]
  exact congrArg ok (decide_eq_decide.mpr (and_congr (by rw [n]) eq))

theorem distinct (rs : List Row) (lookup : Width) (db : indexes rs lookup)
    (noDup : rs.Nodup) : (rs.map Prod.fst).Nodup := by
  apply List.Nodup.map_on _ noDup
  rintro ⟨i,n⟩ hn ⟨j,m⟩ hm same
  change i = j at same
  subst j
  have eq := ((db i n).mpr hn).symm.trans ((db i m).mpr hm)
  rw [Option.some.inj eq]

#print axioms counts
#print axioms policy
#print axioms distinct
end Wasm.Overlap
