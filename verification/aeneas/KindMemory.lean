import KindNames
import KindOwned

/-! Start with both extracted default requests. Carry the two last
explicit names through output mode selection and the borrowed and owned
interfaces, preserving even an empty operand. -/
open Aeneas Aeneas.Std Result kind kind.policy_input
namespace Wasm.Kind

def requestedNames (xs : Edits) : memory.Requests :=
  ⟨finalName (names true xs) none,finalName (names false xs) none⟩

theorem initialNames (xs : Edits) : (memory_init >>= applyNames xs) = ok (requestedNames xs) := by
  simp [memory_init,memory.Requests.Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default,nameHistory,requestedNames]

def pick (switches : List Flag) (edits : Edits) : Result (Option Interface) := do
  let q0 ← kind.init
  let q ← run switches q0
  let m ← memory_init >>= applyNames edits
  m.resolve q

theorem memoryAfterEdits (switches : List Flag) (edits : Edits) :
    let m := binding (requestedNames edits) (state switches empty)
    pick switches edits = ok m ∧
    ∀ v, m = some v →
      ∃ fields, imported v = ok ((source v).isSome,fields,published v) ∧
        own v = ok v ∧ (own v >>= after) = ok ((source v).isSome,fields,published v) ∧
        fields.map pairBytes = source v := by
  intro m
  refine ⟨?_,?_⟩
  · rw [pick,start,bind_ok,history,bind_ok,initialNames,bind_ok,memoryKind]
  · intro v _
    obtain ⟨fields,borrowed,copy,bytes⟩ := named v
    exact ⟨fields,borrowed,owned v,copy,bytes⟩

#print axioms initialNames
#print axioms memoryAfterEdits
end Wasm.Kind
