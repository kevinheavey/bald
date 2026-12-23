import GcState

/-! Section 65 is in the second word. Its read-modify-write finds every bit but the one it sets. -/
open Aeneas Aeneas.Std Result bald_gc_state
namespace LiveMarkCases

private def live : Live where
  base := .from [0#u32,70#u32] (by simp; scalar_tac)
  bits := .from [(0#u64,id),(0#u64,fun bits => ~~~bits)] (by simp; scalar_tac)
  parents := .from [] (by simp)

def MarkBit : Option Bool :=
  match (Live.mark live ⟨0#u32,65#u32⟩).match with
  | .ok out => some out
  | _ => none

end LiveMarkCases
