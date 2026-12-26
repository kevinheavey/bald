import DriverScanSelect
import DriverLivePair
import DriverSlotPair

/-! Relate the returned scan report to the physical ELF record and
instantiate soundness at its actual source atom. -/
namespace LinkReference.Equivalence.DriverScanSelect
open SystemLink SystemLink.Meaning SystemLink.Stages
open DriverNoGrowPair (Run pair marks)
open DriverLivePcWitness (scanInput)
open DriverDomainRela (decode)
open DriverPCNumber.Examples (code target)
open DriverPositiveExample.PC (first a)
open SystemExample (b)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The reference scan leaves its plan unchanged on the same grown
selection whose original rows the driver reports. -/
theorem agreement {changes : Run → Section → Nat → Bool} {fs argv p extra k x}
    (choice : Chose (model changes) fs argv p extra k x) :
    let q := p.grown extra
    Plan.scan q.options q.link q.atoms = .ok q.plan ∧
    ∃ t, pipeline.scan x = some t ∧ t.slots = {} ∧ t.uses = uses q k ∧
      t.slots.Enough q (changes x) k := by
  obtain ⟨eq,run⟩ := replay choice.knows.1
  have ok := result changes choice.knows
  refine ⟨?_,field,ok,rfl,?_,(claim changes).sound _ _ _ _ _ _ _ choice ok⟩
  · rw [eq]
    exact DriverSlotPair.scanned
  · have accepted := run.symm.trans ok
    unfold check at accepted
    split at accepted
    · exact congrArg Report.uses (Option.some.inj accepted).symm
    · contradiction

theorem physical (changes : Run → Section → Nat → Bool) :
    ∃ t, pipeline.scan pair = some t ∧
      t.uses = [((0,1),0,decode first 168)] ∧
      DriverLivePair.Use 0 ⟨0,code⟩ 0 (decode first 168) ∧
      scanInput.atoms[3]? = some ⟨1,target⟩ ∧
      scanInput.plan.place (scanInput.link.key 0 (decode first 168).symbol) =
        .inside 1 target.index 0 ∧
      Slots.serves scanInput t.slots (changes pair) ⟨0,code⟩ 0 = true := by
  obtain ⟨_,_,use,dst,binding,_⟩ := DriverLivePair.positive
  obtain ⟨_,_,_,run,enough⟩ := witness changes
  refine ⟨field,run,?_,use,dst,binding,?_⟩
  · rw [(DriverLivePair.use_iff.mp use).2.2.2]
    rfl
  · have live : marks pair #[a,b] (0,code.index) = true := by kernel_rfl
    exact enough _ (Array.mem_of_getElem? use.1) live 0 (Array.getElem?_eq_some_iff.mp use.2).1

#print axioms agreement
#print axioms physical
end LinkReference.Equivalence.DriverScanSelect
