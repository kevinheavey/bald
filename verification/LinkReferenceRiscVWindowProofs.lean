import LinkReferenceRiscV
import LinkReferenceRiscVBound
import LinkReferenceArchOutput

/-! Derive every offset constraint from the checked source and target
placements and the range of the actual instruction field. -/
namespace LinkReference.RiscV
open Arch LinkObjects LinkPlan Relr.Elf

private def Control (r : Fixup) :=
  r.code = 16 ∨ r.code = 17 ∨ r.code = 44 ∨ r.code = 45

private theorem member {j rs w} (mem : w ∈ windows j rs) :
    w.site ∈ rs ∧ Control w.site := by
  simp only [windows,Id.run] at mem
  split at mem <;> try contradiction
  split at mem <;> try contradiction
  split at mem <;> try contradiction
  obtain ⟨⟨r,id,dest⟩,hit,picked⟩ := List.mem_filterMap.mp mem
  simp only [Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at picked
  obtain ⟨_,_,rfl⟩ := picked
  obtain ⟨u,row,found⟩ := List.mem_filterMap.mp hit
  simp only [Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at found
  obtain ⟨_,allowed,_,_,_,_,rfl,_⟩ := found
  simp [guard,failure] at allowed
  exact ⟨row,show Control u by unfold Control; omega⟩

private theorem span {align j r ws} (kind : Control r)
    (ok : control align j r = .ok ws) :
    let delta := branchTarget j r - r.place j
    delta % 2 = 0 ∧ -(controlSpan r.code : Int) ≤ delta ∧ delta < (controlSpan r.code : Int) := by
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,next⟩ := bind_read ok
  rcases kind with h|h|h|h <;> simp [h,controlSpan] at next ⊢
  · obtain ⟨_,field,_⟩ := bind_read next
    obtain ⟨_,_,step⟩ := bind_read field
    obtain ⟨_,range,_⟩ := bind_read step
    simpa using checked range
  · obtain ⟨_,_,next⟩ := bind_read next
    split at next
    · obtain ⟨_,_,step⟩ := bind_read next
      obtain ⟨_,field,_⟩ := bind_read step
      obtain ⟨_,range,_⟩ := bind_read field
      have valid := checked range
      simp [near] at valid
      omega
    obtain ⟨_,field,_⟩ := bind_read next
    obtain ⟨_,range,_⟩ := bind_read field
    simpa [reachable] using checked range
  · obtain ⟨_,field,_⟩ := bind_read next
    obtain ⟨_,_,step⟩ := bind_read field
    obtain ⟨_,range,_⟩ := bind_read step
    simpa using checked range
  obtain ⟨_,_,step⟩ := bind_read next
  obtain ⟨_,field,_⟩ := bind_read step
  obtain ⟨_,range,_⟩ := bind_read field
  simpa [near] using checked range

/-- Every offset constraint holds in a fully encoded layout when the
source base and the target fall within their predicted intervals. -/
theorem encoded_windows {j rs placed edits out align}
    (placedOK : checkLocations j rs placed edits)
    (encoded : let moved := rs.map (moveFixup j edits)
               materialize placed moved (fun r => encode align placed moved r) = .ok out) :
    (windows j rs).all (·.fits edits) := by
  apply List.all_eq_true.mpr
  intro w mem
  obtain ⟨row,kind⟩ := member mem
  unfold checkLocations at placedOK
  dsimp only at placedOK
  split at placedOK
  · rename_i empty
    simp [List.isEmpty_iff.mp empty] at mem
  have pos := List.all_eq_true.mp placedOK w mem
  simp only [Window.located,decide_eq_true_eq] at pos
  obtain ⟨a,b,c,d⟩ := pos
  refine Window.between_fits ⟨a,b⟩ ⟨c,d⟩ ?_ ?_
  · rcases kind with h|h|h|h <;> simp [h,controlSpan]
  obtain ⟨ws,enc,_⟩ := (materialized encoded).2.2 _
    (List.mem_map_of_mem (f := moveFixup j edits) row)
  let r := moveFixup j edits w.site
  have ctrl : (r.code == 16 || r.code == 17 || r.code == 44 || r.code == 45) = true := by
    change (w.site.code == 16 || w.site.code == 17 || w.site.code == 44 || w.site.code == 45) = true
    rcases kind with h|h|h|h <;> simp [h]
  have skip : ¬(r.code == 18 || r.code == 19) = true := by
    change ¬(w.site.code == 18 || w.site.code == 19) = true
    rcases kind with h|h|h|h <;> simp [h]
  rw [encode,ite_eq_right skip,ite_eq_left ctrl] at enc
  exact span (r := r) kind enc

end LinkReference.RiscV
