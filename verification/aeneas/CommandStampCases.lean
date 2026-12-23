import InputCacheFormat

/-! Certify a command with the hashes of a link. -/
open Aeneas Aeneas.Std Result bald_input_cache_format
namespace CommandStampCases

def certified (full churn command : Std.U64) (h : command.val ≠ 0) : Option Nat :=
  let run := do
    let stamp ← recorded.StrictChurn.from_hashes full churn
    recorded.StrictChurn.for_command stamp (some ⟨⟨command,h⟩⟩)
  match run.match with
  | .ok found => found.map fun r => r.inner.val.val
  | _ => none

/-- A link whose hashes differ. -/
def StampChurn := certified 5#u64 6#u64 5#u64 (by simp)
/-- Another command. -/
def StampCommand := certified 5#u64 5#u64 7#u64 (by simp)

end CommandStampCases
