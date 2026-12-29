import DriverRepeatRender

namespace LinkReference.Equivalence.DriverRepeatRender.Controls
open DriverMergeErrorExtract

private def limited : Report Unit String String String where
  enrich _ := id
  initial := []
  extra := ["another"]
  sort xs := ⟨xs.reverse,List.reverse_perm xs⟩
  render := definitionErrors id 1

private def clean (_ : Unit) : Except String Nat := .ok 37

/-- Reversing places the extra error first. The duplicate is still
delivered but the driver gets only the first line and the limit notice. -/
theorem hidden :
    limited.guardResult [()] (fun _ => ["duplicate"]) = some (false,["another","duplicate"]) ∧
    limited.bind [()] (fun _ => ["duplicate"]) clean =
      .error "another\ntoo many errors emitted, stopping now (use --error-limit=0 to see all 1 more)" := by
  exact ⟨rfl,rfl⟩

private def plain : Report Unit String String String := {limited with extra := []}

/-- An empty message and no message differ at the strict guard. -/
theorem empty :
    plain.bind [()] (fun _ => [""]) clean = .error "" ∧
    plain.bind [()] (fun _ => []) clean = .ok 37 := by
  exact ⟨rfl,rfl⟩

theorem limits :
    definitionErrors id 0 ["a","b"] false = "a\nb" ∧
    definitionErrors id 2 ["a","b"] false = "a\nb" ∧
    definitionErrors id 1 ["a","b","c"] false =
      "a\ntoo many errors emitted, stopping now (use --error-limit=0 to see all 2 more)" := by
  exact ⟨rfl,rfl,rfl⟩

/-- Neither payload equality nor its multiplicity identifies which
shard issued the collision. Both copies survive the sort. -/
theorem erased :
    let d := {plain with enrich := fun _ _ => "", render := fun _ _ => "opaque"}
    d.guardResult [(),()] (fun _ => ["duplicate"]) = some (false,["",""]) ∧
    d.bind [(),()] (fun _ => ["duplicate"]) clean = .error "opaque" := by
  exact ⟨rfl,rfl⟩

#print axioms hidden
#print axioms empty
#print axioms limits
#print axioms erased
end LinkReference.Equivalence.DriverRepeatRender.Controls
