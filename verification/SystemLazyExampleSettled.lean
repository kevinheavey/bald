import SystemLazyExampleAsks
import SystemImportSettled

/-! The files, names and sections that the command selects in LLD's order. -/
namespace SystemLazy
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkArchive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
attribute [local cbv_eval] Std.HashSet.contains_ofList Std.HashSet.isEmpty_emptyWithCapacity Std.HashSet.isEmpty_insert Std.HashMap.isEmpty_emptyWithCapacity Std.HashMap.isEmpty_insert
  Std.HashSet.contains_emptyWithCapacity Std.HashMap.getElem?_emptyWithCapacity
attribute [local cbv_opaque] Std.HashMap.insertIfNew
/-- The first offer of a name stands, with tests that evaluation can decide. -/
@[local cbv_eval] theorem offered (m : Std.HashMap String Nat) (k a : String) (v : Nat) :
    (m.insertIfNew k v)[a]? = if k == a && !m.contains k then some v else m[a]? := by
  rw [Std.HashMap.getElem?_insertIfNew]
  by_cases h : k = a <;> by_cases c : k ∈ m <;> simp [h,c]
@[local cbv_eval] theorem offered_contains (m : Std.HashMap String Nat) (k a : String) (v : Nat) :
    (m.insertIfNew k v).contains a = (k == a || m.contains a) := Std.HashMap.contains_insertIfNew

/-! The search, and what it finds. -/
evaluated supp : List SystemLink.Input := SystemLink.supplied o1 inputs
evaluated settled : ResultOf (SystemLink.Fate × Std.HashMap String Nat) := SystemLink.settleNames o1 inputs
noncomputable def fateOf : ResultOf (SystemLink.Fate × Std.HashMap String Nat) → SystemLink.Fate | .ok x => x.1 | .error _ => ⟨o1,SystemLink.Linkage.make default,none⟩
evaluated fate : SystemLink.Fate := fateOf settled
evaluated index : Std.HashMap String Nat := SystemImport.indexOf settled
theorem settles : SystemLink.settleNames o1 inputs = .ok (fate,index) := by rw [settled_is,← fate_is,← index_is]; rfl
evaluated trimmed : ResultOf (SystemLink.Fate × List SystemLink.Atom) := SystemLink.trim inputs fate index
evaluated atoms : List SystemLink.Atom := SystemImport.atomsOf trimmed
theorem trims : SystemLink.trim inputs fate index = .ok (fate,atoms) := by rw [trimmed_is,← atoms_is]; rfl
end SystemLazy
