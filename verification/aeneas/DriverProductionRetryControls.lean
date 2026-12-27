import DriverProductionRetryRoute
import DriverAddressPassControls

/-! Exercise the decision on the returned addresses of a two-section
GNU link. Keep relaxation and wide symbol values enabled. The slow
continuation returns a distinguishable hint, never the final answer. -/
open Aeneas Aeneas.Std Result
namespace DriverProductionRetry.Controls
open DriverAddressPass DriverAddressPass.Route DriverAddressPass.Sample
open LoadStage
open LayoutExample (value)
open bald_layout_assign_addresses

private def check (change : Fields → Fields) : Option (Option (Nat × Nat)) := do
  let gs ← value (bald_layout_segments.default_segments (over grouped sections) order LayoutExample.grouping)
  let (r,ys,_,_) ← value (ordinary.route (σ := Unit) site false
    (over wrap (over DefaultCalls.given sections)) (DefaultCalls.vec seg (DefaultCalls.vec DefaultCalls.back gs)) Route.nil)
  let some (.Ok a) := r | none
  let places := ys.val.map fun y =>
    if y.flags.val.testBit 1 then SystemLink.Stages.Place.mk y.addr.val y.offset.val y.size.val else ⟨0,0,0⟩
  let x : Fields :=
    { image := ⟨places.toArray,[],a.file_data_end.val,0⟩, info := none, generated := none,
      header := none, omitted := false, estimated := true, proof := none, ranges := [(8,4)],
      reserved := 0, relax := true, scans := [false,false], wide := true }
  let act ← value (step { shared := false, moves := false, page := 4096, relro := false, now := false, stack := none }
    (change x) (fun prior n => (prior.val,n)))
  return resume (some (9,9)) act

#guard check id == some none
#guard check (fun x => {x with header := some 1}) == some (some (0,1))
#guard check (fun x => {x with header := some 1, reserved := 1}) == some none
#guard check (fun x => {x with header := some 1, ranges := [], reserved := 2}) == some (some (0,0))
#guard check (fun x => {x with scans := [false,true]}) == some (some (9,9))
#guard check (fun x => {x with info := some ()}) == some (some (9,9))
#guard check (fun x => {x with generated := some ()}) == some (some (9,9))
#guard check (fun x => {x with image := {x.image with
  places := x.image.places.push ⟨DriverLastHint.limit,0,0⟩}}) == some (some (9,9))

end DriverProductionRetry.Controls
