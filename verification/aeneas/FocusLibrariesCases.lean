import ResolveDemandState

/-! Two libraries that define nothing. -/
open Aeneas Aeneas.Std Result bald_resolve_demand_state
namespace FocusLibrariesCases

private def nothing {T : Type} : alloc.vec.Vec T := alloc.vec.Vec.new T

private def seen : FirstSeen := ⟨nothing,nothing,nothing,false,nothing,nothing,nothing,⟨[]⟩⟩

def EachLibrary : Option (Nat × Nat) :=
  match (focus .alone seen (Array.make 2#usize [nothing,nothing]).to_slice (Array.repeat 0#usize false).to_slice).match with
  | .ok (a,b) => some (a.val.length,b.val.length)
  | _ => none

end FocusLibrariesCases
