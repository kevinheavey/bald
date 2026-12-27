import DriverInterpPairAgreement
import DriverInterpPairFinish

/-! Change just the low byte of the second p_type in the PC32 output.
The first row still passes, and e_type and the relocated word are intact. -/
namespace LinkReference.Equivalence.DriverPositiveExample.PC
open DriverNoInterpreter Relr.Elf SystemLink.Meaning

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

theorem changedRow :
    let b := own.set! 120 3
    number b 16 2 = 2 ∧ number b 4099 4 = 1 ∧
    1 < number b 56 2 ∧ number b 32 8 = 64 ∧
    number b 64 4 ≠ 3 ∧ number b 120 4 = 3 := by
  rw [← file_is]
  have bound : 120 < file.size := by decide_cbv
  have edit : bytes (file.set! 120 3) = fun i => if 120 = i then 3 else bytes file i := by
    funext i
    unfold bytes
    by_cases h : i < file.size
    · have hi : i < (file.set! 120 3).size := by simpa
      rw [dite_eq_left hi,dite_eq_left h]
      change ((file.set! 120 3)[i]'hi).toNat = _
      rw [ByteArray.getElem_set! _ _ _ _ bound h]
      split <;> rfl
    · simp [h,show 120 ≠ i by omega]
  dsimp only
  simp only [number,edit]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide_cbv

theorem rejected : ¬ NoInterp (own.set! 120 3) ∧ ¬ Means program (own.set! 120 3) := by
  obtain ⟨_,_,count,start,_,bad⟩ := changedRow
  have fails : ¬ NoInterp (own.set! 120 3) := by
    intro absent
    apply absent 1 count
    rw [start]
    exact bad
  exact ⟨fails,fun means => fails (staticMeans
    (program_static staticOutput.executable staticOutput.selected) means)⟩

theorem noExtension : ¬ LinkFinish.Extends own (own.set! 120 3) :=
  fun ext => rejected.1 (noInterpAfterFinish ext)

#print axioms noExtension
#print axioms rejected
end LinkReference.Equivalence.DriverPositiveExample.PC
