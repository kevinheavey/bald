import InputCacheCheck

/-! Store a revision and read it back, whole and damaged. -/
open Aeneas Aeneas.Std Result bald_input_cache_check
namespace RevisionStampCases

/-- What the reader makes of the field for revision 5 after `edit`. -/
def read (edit : List Std.U8 → List Std.U8) : Option (Option Nat) :=
  let run := do
    let field ← revision_bytes (some ⟨⟨5#u128,by simp⟩⟩)
    let bytes := (edit field.val).take 32
    read_revision (.from bytes (by have := List.length_take_le 32 (edit field.val); simp only [bytes]; scalar_tac))
  match run.match with
  | .ok (some found) => some (found.map fun r => r.inner.val.val)
  | _ => none

def RevisionWhole := read id
def RevisionDamaged := read (·.set 31 0#u8)

end RevisionStampCases
