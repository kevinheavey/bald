import DriverLivePcWitness

namespace LinkReference.Equivalence.DriverLivePcWitness
open SystemLink SystemLink.Stages
open DriverPCNumber.Examples (code target pc32)

/-- Both text atoms are present. Only the first supplies row zero,
and the byte offset of the field is not its relocation number. -/
theorem indices :
    (Slots.source scanInput ⟨0,code⟩).relocs[0]? = some pc32 ∧
    (Slots.source scanInput ⟨1,target⟩).relocs[0]? = none ∧
    (Slots.source scanInput ⟨0,code⟩).relocs[pc32.offset]? = none := by
  obtain ⟨_,_,_,_,_,_,first,last,row,_⟩ := witness
  refine ⟨row,?_,?_⟩
  · cases h : (Slots.source scanInput ⟨1,target⟩).relocs[0]? with
    | none => rfl
    | some r => exact absurd (Prod.mk.inj (onlyUse (Array.mem_of_getElem? last) h)).1 (by decide)
  · cases h : (Slots.source scanInput ⟨0,code⟩).relocs[pc32.offset]? with
    | none => rfl
    | some r =>
      have use := onlyUse (Array.mem_of_getElem? first) h
      exact absurd (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj use).2).2).1 (by decide)

#print axioms indices
end LinkReference.Equivalence.DriverLivePcWitness
