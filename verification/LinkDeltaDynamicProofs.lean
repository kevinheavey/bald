import Lean
import LinkDeltaRequest

namespace LinkDelta.Dynamic

private def absent : Files := fun _ => none
private def request : Request := {dst := 1, soname := [], inputs := [.library 2 true]}

#guard match update absent request.edit with
  | .error "missing library" => true
  | _ => false
#guard ((execute incremental absent [request.edit,request.edit]).2 1).isNone
#guard ((execute incremental (install absent 1 "old".toUTF8)
  [request.edit,request.edit]).2 1).map ByteArray.data == some "old".toUTF8.data

run_cmd do
  for name in [``exact_target,``certified,``no_stores,``edits,``project,``project_append,
      ``installed,``failure,``Request.fresh_link,``Request.repair_link,``requests] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end LinkDelta.Dynamic
