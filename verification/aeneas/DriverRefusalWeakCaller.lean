import DriverRefusalWeakProvider

/-! To leave f itself unresolved, use the unedited caller without b.o.
The two-object MissingPair instead changes the spelling to g. -/
open Aeneas Aeneas.Std Result BindFinish DriverResolvedStrong
namespace LinkReference.Equivalence.DriverRefusalWeak
open DriverProductionRefusal DriverDiagClosed
open bald_resolve_walk (Inputs Contents places spelling nameAt)
open bald_resolve_assign (Tabled At Three)
open Relr.Elf.Objects (FileInfo)
open bald_undefined_diagnose DriverDiagLive
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {α δ ρ σ : Type} [SharedTypes.Foreign α] [bald_undefined_diagnose.Foreign δ]
  [bald_resolve_walk.Foreign ρ] [bald_resolve_assign.Foreign σ]
  {p : BaldStage.Program α} {j : Job δ}
open bald_input_types (GlobalId)
variable {b : Batch ρ p} {f i : Nat} {z : ElfRow}


open private readAt from DriverRefusalWeakInputs

def unedited : ElfRow := {missingRow with «name» := [102]}

theorem callerOnly (t : Tables σ b j) (raw : b.raw = [DriverPositiveExample.PC.first]) :
    DriverGnuDomain.Domain DriverPositiveExample.PC.files (DriverGnuDomain.argv false ["a.o"]) ∧
      Retained p j 0 1 ∧ b.Unprovided [102] ∧ Nonempty (Flag j 0 2) := by
  have d := b.direct 0 (by decide)
  have size : b.inputs.files.val.length = 1 := by rw [← d.size,d.rows.size,raw]; rfl
  obtain ⟨ordered,a⟩ := readAt (b := b) (f := 0) (by rw [raw]; rfl) original
  have order : Ordered b := by
    intro f hf
    rw [show f = 0 by omega]
    exact ordered
  have entry : b.AtRow 0 1 startRow :=
    ⟨by omega,by rw [← Array.getElem?_toList,a]; rfl,by decide⟩
  have target : b.AtRow 0 2 unedited :=
    ⟨by omega,by rw [← Array.getElem?_toList,a]; rfl,by decide⟩
  have all : ∀ f i z, b.AtRow f i z → f = 0 ∧
      ((i = 1 ∧ z = startRow) ∨ (i = 2 ∧ z = unedited)) := by
    rintro f i x ⟨hf,hi,nz⟩
    obtain rfl : f = 0 := by omega
    rw [← Array.getElem?_toList,a] at hi
    have := (List.getElem?_eq_some_iff.mp hi).1
    simp only [List.length_cons,List.length_nil] at this
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      simp at hi <;> subst x <;> first | exact absurd rfl nz | simp [unedited]
  have absent : b.Unprovided [102] := by
    intro f i x h eq
    rcases (all _ _ _ h).2 with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact absurd eq (by decide)
    · exact ⟨rfl,rfl⟩
  refine ⟨DriverGnuDomain.callerOnly,?_,absent,
    reference t order target absent (by unfold Short; decide) (by unfold Three; decide)⟩
  apply retained t entry rfl (by decide) (by unfold Three; decide)
  intro f i h
  obtain ⟨x,row,bind,nz,_⟩ := d.rows.provider h
  obtain ⟨file,one | two⟩ := all f i x ⟨by rw [← d.size]; exact h.file,row,by rw [bind]; decide⟩
  · exact ⟨file,one.1⟩
  · rw [two.2] at nz
    exact absurd rfl nz

#print axioms callerOnly
end LinkReference.Equivalence.DriverRefusalWeak
