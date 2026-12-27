import DriverEagerOriginDirect

/-! Exercise the translated setters and scan with the caller projection.
The key-sensitive payload accepts exactly the keyless invocation. -/
open Aeneas Aeneas.Std Result bald_input_origin
namespace DriverEagerOrigin

private def keyless : Option Nat → Option String
  | none => some "decoy.a(file.o)"
  | some _ => none

theorem key_controls :
    ParseOrigin.expandObject keyless true 1024 1 true false false =
      some ("decoy.a(file.o)",⟨0x80000000,1024,0⟩) ∧
    ParseOrigin.expandObject keyless false 1024 1 false true false =
      some ("decoy.a(file.o)",⟨0,1024,0⟩) ∧
    ParseOrigin.expandObject keyless true 1024 1 true true false = none ∧
    ParseOrigin.expandObject keyless true 1024 1 true false true = none := by
  decide

theorem boundaries :
    Origin.with_archive_name_len ⟨2147483653#u32,7#u32,31#u32⟩ 2147483648#u32 = fail .assertionFailure ∧
    Origin.with_archive_name_len ⟨2147483653#u32,7#u32,31#u32⟩ 2147483647#u32 =
      ok ⟨4294967295#u32,7#u32,31#u32⟩ ∧
    ParseOrigin.eager (some "x") true 0x80000000 7 = none := by
  rw [archive_exact,archive_exact]
  exact ⟨by rw [ite_eq_right (by decide)],by rw [ite_eq_left (by decide)]; rfl,by decide⟩

open bald_input_rank
private instance : Foreign Unit := ⟨Unit⟩

private def file : bald_args_common.Input :=
  ⟨.File (.Borrowed (toStr "decoy.a(file.o)")),true,false,false,false,false,false,false,false,false,0#u32⟩

/-- Reusing the same bytes and native name cannot reuse the first rank. -/
theorem duplicate :
    ∃ rs first second, scan_ranks (Array.make 2#usize [file,file]).to_slice 0#u32 = ok rs ∧
      rs.val = [first,second] ∧
      ParseOrigin.expandObject keyless true first.bv 1 true false false =
        some ("decoy.a(file.o)",⟨0x80000000,1024,0⟩) ∧
      ParseOrigin.expandObject keyless true second.bv 1 true false false =
        some ("decoy.a(file.o)",⟨0x80000000,2048,0⟩) ∧ first ≠ second := by
  obtain ⟨rs,run,size,values⟩ := bald_input_parse.DriverDirectOrigins.ungrouped
    (Array.make 2#usize [file,file]).to_slice 0#u32
    (by change 0 + 1024 * 2 ≤ Std.U32.max; rw [Std.U32.max_eq]; decide)
    (by change ∀ x ∈ [file,file], _; simp [file])
  change rs.val.length = 2 at size
  have one := values 0 (by omega)
  have two := values 1 (by omega)
  have a : rs.val[0]'(by omega) = 1024#u32 := UScalar.eq_of_val_eq one
  have b : rs.val[1]'(by omega) = 2048#u32 := UScalar.eq_of_val_eq two
  refine ⟨rs,1024#u32,2048#u32,run,?_,by decide,by decide,by decide⟩
  apply List.ext_getElem
  · exact size
  intro i hi _
  rw [size] at hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact a
  · exact b

#print axioms key_controls
#print axioms boundaries
#print axioms duplicate

end DriverEagerOrigin
