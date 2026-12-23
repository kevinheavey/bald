import LlvmLtoTypes

/-! Two requests to stop after ThinLTO indexing. -/
open Aeneas Aeneas.Std Result bald_llvm_lto_types
namespace IndexListCases

/-- Whether the link stops, and its list, after two requests. -/
def after (a b : Option (List Std.U8)) : Option (Bool × Option (List Nat)) :=
  let run := do
    let mode ← index_only.IndexOnly.request index_only.State.Link a
    let mode ← index_only.IndexOnly.request mode b
    let on ← index_only.IndexOnly.enabled mode
    let list ← index_only.IndexOnly.list mode
    ok (on,list.map fun p => List.map UScalar.val (p : List Std.U8))
  match run.match with
  | .ok r => some r
  | _ => none

def IndexKept := after (some [97#u8]) none
def IndexCleared := after (some [97#u8]) (some [])

end IndexListCases
