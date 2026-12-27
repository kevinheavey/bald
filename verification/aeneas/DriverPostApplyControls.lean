import DriverPostApply

namespace DriverPostApply
open Mir

private def ordinary : Options := ⟨false,true,[],false,none,false,none,false⟩
private def globals := [7,11,13]
private def rows : List (Option (List Bool)) := [some [false,true],none]

/-- Nonempty, distinct tables and an actual discarded section. -/
theorem inhabited_path :
    post Nat ordinary false false globals rows =
      some (.ok (.folds []), .resolution globals, .discarded rows) :=
  apply_preserves _ _ _ rfl rfl rfl rfl

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

/-- Each change leaves the certified fragment. None here means that a
different block needs verification, not that Bald rejects the command. -/
theorem boundaries :
    post Nat {ordinary with noDefineCommon := true} false false globals rows = none ∧
    post Nat {ordinary with symbols := ["main"]} false false globals rows = none ∧
    post Nat {ordinary with counts := some "stats"} false false globals rows = none ∧
    post Nat {ordinary with icf := some false} false false globals rows = none ∧
    post Nat {ordinary with icf := some true} false false globals rows = none ∧
    post Nat ordinary true false globals rows = none ∧
    post Nat ordinary false true globals rows = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- GC and binding are immaterial when the slice is empty. -/
theorem empty_first :
    post Nat {ordinary with gc := true, lld := true} false false globals rows =
      some (.ok (.folds []), .resolution globals, .discarded rows) :=
  apply_preserves _ _ _ rfl rfl rfl rfl

#print axioms inhabited_path
#print axioms boundaries
#print axioms empty_first
end DriverPostApply
