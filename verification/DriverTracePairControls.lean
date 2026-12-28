import DriverTracePair
import DriverPositiveExampleControls

namespace LinkReference.Equivalence.DriverTracePair.Controls
open DriverPositiveExample DriverTraceFlags
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

/-- Both ends of the PC32 use contribute to the same output row. The
field at offset 3 of the first piece has actually changed. -/
theorem live :
    PC.program.link.place (PC.program.link.key 0 2) = .inside 1 1 0 ∧
    PC.image.layout.sections[0]!.pieces = #[(0,0),(3,8)] ∧
    Relr.Elf.number PC.first 67 4 = 0 ∧ Relr.Elf.number PC.own 4099 4 = 1 ∧
    word PC.first 1 = 6 ∧ word LinkShared.second 1 = 6 ∧
    header PC.own 1 = some (CoreLink.letters ".text",1,6) := by
  refine ⟨PC.crossFile.2.1,by kernel_rfl,PC.patched.1,?_,?_,?_,directory.2.1⟩
  · have patched := PC.patched.2
    rw [PC.refers] at patched
    exact congrArg (fun t => t.2.2) (Option.some.inj patched)
  · kernel_rfl
  · kernel_rfl

private noncomputable def edit (j : Nat) (v : UInt8) := PC.file.set! j v

private theorem editSize (j : Nat) (v : UInt8) : (edit j v).size = PC.file.size :=
  ByteArray.size_set! _ _ _

private theorem editByte (j : Nat) (v : UInt8) (i : Nat) :
    Short.byte (edit j v) i =
      if j = i ∧ i < PC.file.size then v.toNat else Relr.Elf.bytes PC.file i := by
  rw [← Short.byte_eq]
  unfold Relr.Elf.bytes
  by_cases h : i < PC.file.size
  · rw [dite_eq_left (by rw [editSize]; exact h),dite_eq_left h]
    by_cases eq : j = i
    · rw [ite_eq_left ⟨eq,h⟩]
      subst j
      exact congrArg UInt8.toNat (ByteArray.getElem_set!_self PC.file i v h)
    · rw [ite_eq_right (fun e => eq e.1)]
      exact congrArg UInt8.toNat (ByteArray.getElem_set!_ne PC.file j i v eq h)
  · rw [dite_eq_right (by rw [editSize]; exact h),dite_eq_right h,ite_eq_right (fun e => h e.2)]

attribute [local cbv_opaque] edit
attribute [local cbv_eval] editSize editByte

/-- At e_shoff + 64 + 8, swap in the data flags. At the last byte of
the next flag word, set bit 56. Both rows still decode by name and kind. -/
theorem mutations :
    header (PC.own.set! 8296 3) 1 = some (CoreLink.letters ".text",1,3) ∧
    header (PC.own.set! 8367 1) 2 = some (CoreLink.letters ".data",1,0x100000000000003) := by
  rw [← PC.file_is]
  change header (edit 8296 3) 1 = _ ∧ header (edit 8367 1) 2 = _
  -- Project the requested fields before evaluating the section table.
  simp only [header,Short.readSections,Array.getElem?_map,Array.getElem?_range,
    Option.map_map,Function.comp_def,Short.readSection]
  decide_cbv

#print axioms live
#print axioms mutations
end LinkReference.Equivalence.DriverTracePair.Controls
