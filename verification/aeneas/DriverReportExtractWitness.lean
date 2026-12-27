import DriverReportExtract
import DriverReportExtractSample

open Aeneas Aeneas.Std Result bald_resolve_walk region DriverReportExtractSample
namespace DriverReportExtract

/-- The premises hold simultaneously for two strong definitions of x. -/
theorem reached :
    let c := sink (object false 1#u16 0#u32) (object true 1#u16 0#u32)
    ∃ out, Clashes.Insts.Bald_resolve_walkReport.report c globalX 1#usize 2#usize ⟨false⟩ = ok out ∧
      (∃ text, out.errors.val = [⟨text,.Duplicate⟩]) ∧
      out.places.val = [⟨.Ok (0#usize,1#usize),1#usize,2#usize⟩] := by
  intro c
  have first : wide previous.file = 0#usize := by apply UScalar.eq_of_val_eq; simp [previous,wide]
  have second : wide previous.sym = 1#usize := by apply UScalar.eq_of_val_eq; simp [previous,wide]
  have a : Ordinary (object false 1#u16 0#u32) (wide previous.sym) := by
    rw [second]
    exact ⟨le_rfl,⟨_,rfl,rfl⟩,⟨sym 1#u16,rfl,by decide +kernel⟩⟩
  have b : Ordinary (object true 1#u16 0#u32) 2#usize :=
    ⟨le_rfl,⟨_,rfl,rfl⟩,⟨sym 1#u16,rfl,by decide +kernel⟩⟩
  obtain ⟨out,run,errors,places⟩ := strict_gnu c globalX previous 1#usize 2#usize _ _ rfl rfl
    (by rw [first]; rfl) rfl a b (bytes := bytes) (shown := .Borrowed (toStr "x")) rfl rfl
    (by simp [c,sink]; scalar_tac) (by simp [c,sink]; scalar_tac)
  rw [first,second] at places
  exact ⟨out,run,errors,places⟩

#print axioms reached
end DriverReportExtract
