import DriverMapExtract

/-!
The fresh leaf of DriverMapExtract.walk records the decision but discards
the local environment and successor. Recover those from the same writes,
switch operands and exits. Only the sym ≤ total arm is needed here. The
caller discharges this restriction using DriverMapExtract.bounds.
-/
namespace DriverMapReturn
open Aeneas.Control Aeneas.Control.Data Control_bald_output_prepare DriverMapExtract

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private def live (e : Env) : Bool :=
  get e "_5" == .file && get e "_7" == .raw .total &&
  get e "_11" == .flag false && get e "_19" == .size .total &&
  get e "_28" == .size .sym && get e "_63" == .flag false &&
  get e "_68" == .flag false && get e "_121" == .mapCall

/-- Preserve the additional request fields that were dead for the
decision alone. Require unique copies in block zero and no redefinition. -/
private def fields (pc : Nat) (row : List Write) : Bool :=
  let extra := row.filter fun w => ["_12", "_17", "_18"].contains w.place
  if pc == 0 then extra == [
    ⟨"_12", .use (.copy "_2.streaming_write" .bool)⟩,
    ⟨"_17", .use (.copy "_2.stored" .other)⟩,
    ⟨"_18", .use (.copy "_2.tail" .other)⟩]
  else extra.isEmpty

def resume : Nat → Nat → Env → Option Nat
  | 0, _, _ => none
  | fuel+1, pc, before => do
    let row ← data_fn_mapOutput.row? pc
    guard (fields pc row)
    let e ← row.foldlM (DriverMapExtract.write ⟨false,false,false⟩) before
    match ← exitAt pc with
    | .jump n =>
      if get e "_121" == .mapCall then do
        guard (live e)
        return n
      else resume fuel n e
    | .switch (.variant s) cs fb => do
      let (key, env) ← variant false e s
      resume fuel (← arm cs fb key) env
    | .switch (.value s) cs fb => do
      guard (s.startsWith "move ")
      let b ← match get e (s.drop 5).toString with
        | .flag b => some b
        | .test (.gt .sym .total) => some false
        | _ => none
      resume fuel (← arm cs fb (toString b)) e
    | _ => none

theorem continuation : resume 48 0 input = some 111 := by decide +kernel

theorem reached (r : Request) (h : Ordinary r) (fresh : r.prepared = none)
    (valid : r.sym ≤ r.total) :
    run r = some .fresh ∧ resume 48 0 input = some 111 := by
  exact ⟨by rw [choice r h, ite_eq_right (by omega), fresh], continuation⟩

#print axioms continuation
#print axioms reached
end DriverMapReturn
