import DriverProductionMaterialize

/-! Distinguish short masks from failures, and keep repeated occurrences. -/
open Aeneas Aeneas.Std Result bald_input_parse
namespace DriverProductionMaterialize

theorem masks :
    kept [7,9,7] [true,false,true] = [(0,7),(2,7)] ∧
    kept [7,9,7] [false,true] = [(1,9)] ∧
    kept [7] [false,true] = [] ∧
    kept [7,9] [false,false] = [] ∧
    kept [7,9] [false,true] ≠ [(0,9)] := by decide

variable {σ : Type} [Foreign σ]

theorem outcomes (a : File σ) (e : anyhow.Error) :
    direct? (ok (.Ok (some a))) id = some a ∧
    direct? (ok (.Ok none)) (id : File σ → File σ) = none ∧
    direct? (ok (.Err e)) (id : File σ → File σ) = none ∧
    direct? (fail .panic) (id : File σ → File σ) = none ∧
    direct? div (id : File σ → File σ) = none := by
  simp [direct?]

theorem middle_error (a b : File σ) (e : anyhow.Error) :
    [ok (.Ok (some a)),ok (.Err e),ok (.Ok (some b))].mapM
      (fun r => direct? r (id : File σ → File σ)) = none :=
  failed (x := ok (.Err e)) (by simp) (by simp [direct?])

theorem bitcode [Calls σ] (par : bald_par.Par)
    (storage : bald_input_storage.LinkStorage (σ := σ)) (options : ParseOptions (σ := σ))
    (nm : Str) (d : Slice Std.U8) (bit : bald_input_scan.is_bitcode d = ok true) :
    probe par storage options nm d = ok (.Ok none) := by
  simp [probe,bit]

/-- Actual LLVM magic, the wrapper form, and a truncated prefix. -/
theorem magic :
    bald_input_scan.is_bitcode (.from [66#u8,67#u8,192#u8,222#u8] (by scalar_tac)) = ok true ∧
    bald_input_scan.is_bitcode (.from [222#u8,192#u8,23#u8,11#u8] (by scalar_tac)) = ok true ∧
    bald_input_scan.is_bitcode (.from [66#u8,67#u8,192#u8] (by scalar_tac)) = ok false := by
  simp [bald_input_scan.is_bitcode, core.slice.Slice.starts_with,
    core.slice.cmp.PartialEqSlice.eq_u8, Std.Array.to_slice, Std.Array.make, Slice.length, lift]

#print axioms magic
#print axioms masks
#print axioms outcomes
#print axioms middle_error
#print axioms bitcode

end DriverProductionMaterialize
