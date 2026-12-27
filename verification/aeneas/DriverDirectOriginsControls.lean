import Mathlib.Tactic.IntervalCases
import DriverDirectOriginsBatch

/-! A native spelling is not an archive member. Repeating a path does
not collapse its scan positions, but a group can share a rank. -/
open Aeneas Aeneas.Std Result
namespace bald_input_parse.DriverDirectOrigins
open bald_input_origin (Origin)

theorem native_bit :
    Origin.with_native ⟨0#u32,0#u32,0#u32⟩ true = ok (initial true) ∧
    Origin.with_native (initial true) false = ok (initial false) ∧
    initial true ≠ initial false := by
  refine ⟨?_,?_,fun eq => ?_⟩
  · simp only [Origin.with_native,lift,bind_ok,ite_true]; rfl
  · simp only [Origin.with_native,lift,bind_ok,Bool.false_eq_true,ite_false]; rfl
  have bad : (2147483648 : Nat) = 0 := congrArg (fun o => o.archive_name_len.val) eq
  contradiction

/-- Changing the native flag must preserve an existing archive length,
rank and extraction marker. -/
theorem archive_control :
    Origin.with_native ⟨9#u32,1024#u32,2147483650#u32⟩ true =
      ok ⟨2147483657#u32,1024#u32,2147483650#u32⟩ := by
  simp only [Origin.with_native,lift,bind_ok,ite_true]; rfl

open bald_input_rank
private instance : bald_input_rank.Foreign Unit := ⟨Unit⟩

private def file (g : Std.U32) : bald_input_rank.bald_args_common.Input :=
  ⟨.File (.Borrowed (toStr "a.o")),true,false,false,false,false,false,false,false,false,g⟩

theorem repeated_path :
    ∃ rs, scan_ranks (Array.make 4#usize [file 0#u32,file 0#u32,file 3#u32,file 3#u32]).to_slice
        1024#u32 = ok rs ∧
      rs.val.map (·.val) = [2048,3072,4096,4096] ∧ rs.val[4]? = none := by
  obtain ⟨rs,run,size,atIndex⟩ := InputRanks.scan_ranks_count
    (Array.make 4#usize [file 0#u32,file 0#u32,file 3#u32,file 3#u32]).to_slice 1024#u32 (by
      change 1024 + 1024 * 4 ≤ Std.U32.max
      rw [Std.U32.max_eq]
      decide)
  change rs.val.length = 4 at size
  refine ⟨rs,run,?_,List.getElem?_eq_none (by omega)⟩
  apply List.ext_getElem
  · rw [List.length_map,size]; rfl
  intro i hi _
  rw [List.getElem_map,atIndex]
  rw [List.length_map,size] at hi
  interval_cases i <;> rfl

#print axioms native_bit
#print axioms archive_control
#print axioms repeated_path

end bald_input_parse.DriverDirectOrigins
