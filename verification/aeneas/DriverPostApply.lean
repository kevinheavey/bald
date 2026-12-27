import DriverPostApplyMir

namespace DriverPostApply
open Mir

-- BEGIN MIR
def program : Program := fun f pc =>
  match f, pc with
  | .enabled, 0 => some ⟨[(2, .read 1 [0])], .switch 2 [(0, 2)] 1⟩
  | .enabled, 1 => some ⟨[(0, .scalar 1)], .jump 3⟩
  | .enabled, 2 => some ⟨[(0, .read 1 [1])], .jump 3⟩
  | .enabled, 3 => some ⟨[], .ret⟩
  | .phase, 0 => some ⟨[(4, .read 1 [])], .call 3 .enabled [4] 1⟩
  | .phase, 1 => some ⟨[], .switch 3 [(0, 50)] 2⟩
  | .phase, 50 => some ⟨[], .ret⟩
  | .report, 0 => some ⟨[(27, .read 2 [0]), (7, .empty 27)], .jump 1⟩
  | .report, 1 => some ⟨[], .switch 7 [(0, 3)] 2⟩
  | .report, 2 => some ⟨[(0, .okUnit)], .jump 17⟩
  | .report, 17 => some ⟨[], .ret⟩
  | .apply, 0 => some ⟨[(4, .read 3 [0]), (5, .read 3 [1]), (6, .read 3 [2]), (7, .read 3 [3]), (8, .read 3 [4]), (9, .read 3 [5]), (10, .read 3 [6]), (11, .read 3 [7]), (12, .read 3 [8]), (13, .read 3 [9]), (14, .read 4 [0])], .switch 14 [(0, 28)] 1⟩
  | .apply, 28 => some ⟨[(48, .read 4 [2]), (49, .read 12 []), (50, .read 13 []), (51, .read 4 [4, 0, 7])], .call 47 .report [2, 48, 7, 49, 50, 51] 29⟩
  | .apply, 29 => some ⟨[(46, .branch 47)], .jump 30⟩
  | .apply, 30 => some ⟨[(52, .tag 46 [])], .switch 52 [(0, 31), (1, 32)] 5⟩
  | .apply, 31 => some ⟨[(55, .gc)], .call 54 .phase [5, 55] 33⟩
  | .apply, 33 => some ⟨[(56, .tag 4 [3])], .switch 56 [(1, 34), (0, 38)] 5⟩
  | .apply, 38 => some ⟨[(66, .read 4 [4, 4]), (67, .read 4 [4, 5]), (65, .pair 66 67), (68, .tag 65 [0])], .switch 68 [(0, 43)] 39⟩
  | .apply, 43 => some ⟨[(70, .newVec)], .jump 44⟩
  | .apply, 44 => some ⟨[(0, .ok 70)], .jump 51⟩
  | .apply, 51 => some ⟨[], .ret⟩
  | _, _ => none
-- END MIR

/-- Project only fields read along the execution. The count path is
observed through its discriminant. The IcfArg discriminants come from
bald-args-common, checked alongside the MIR. -/
structure Options where
  noDefineCommon : Bool
  executable : Bool
  symbols : List String
  gc : Bool
  counts : Option String
  lld : Bool
  icf : Option Bool
  relocatable : Bool

variable {R D F : Type}
local notation "V" => Value R D F

def why (o : Options) : V :=
  .record [.symbols o.symbols, .scalar o.gc.toNat, .unit]

def request (o : Options) (print trace : Bool) (r : R) (d : D) : V :=
  let binding : V := .record [.unit,.unit,.unit,.unit,.unit,.unit,.unit,.scalar o.lld.toNat]
  let mode := match o.icf with | none => 0 | some false => 1 | some true => 2
  let icf : V := .record [binding,.unit,.unit,.unit,.scalar mode,.scalar o.relocatable.toNat]
  let options : V := .record [.scalar o.noDefineCommon.toNat,.scalar o.executable.toNat,
    why o,.scalar o.counts.isSome.toNat,icf]
  let timer : V := .record [.scalar print.toNat,.scalar trace.toNat]
  .record [options,timer,.unit,.unit,.unit,.unit,.unit,.unit,.resolution r,.discarded d]

def post (F : Type) (o : Options) (print trace : Bool) (r : R) (d : D) :
    Option (Value R D F × Value R D F × Value R D F) := do
  let s ← run program .apply 12 0 (frame .apply [.unit,.unit,request o print trace r d])
  return (← s 0, ← s 12, ← s 13)

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

theorem report_why_live (gc lld : Bool) (r : R) (d : D) :
    (run program .report 4 0 (frame .report
      [.unit,.record [.symbols [],.scalar gc.toNat,.unit],.unit,
       .resolution r,.discarded d,.scalar lld.toNat]) >>= (· 0)) =
      some (Value.ok (.unit : V)) := by rfl

/-- The registers holding the two mutable borrows survive the actual
return. No assumption about table shape, global definitions, GC or
binding is needed. Logging and trace sampling are off. -/
theorem apply_preserves (o : Options) (r : R) (d : D)
    (common : o.noDefineCommon = false) (names : o.symbols = [])
    (counts : o.counts = none) (icf : o.icf = none) :
    post F o false false r d = some (.ok (.folds []), .resolution r, .discarded d) := by
  cases o
  simp only at common names counts icf
  subst_vars
  rfl

#print axioms report_why_live
#print axioms apply_preserves
end DriverPostApply
