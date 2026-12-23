import LinkGuardDynamic
import LinkHistoryPlannedDriver

/-! The guard with the comparison of recorded commands. Here both files use the same libraries. -/
namespace LinkHistoryClients.Planned
open LinkDelta.Planned LinkGuardDynamic
open LinkObjects (bind_read)

/-- A file of the other linker is only used if it compares equal to our own link with the libraries of that moment. -/
theorem guarded {fs : Files} {e : Change Source} {b : ByteArray} (used : repair policy fs e = .ok ⟨b,none⟩) :
    LinkObjects.Observed.Produced (fs e.recipe.dst) e.kind e.plan b ∧
    ∃ l k a, Uses e.recipe fs l ∧ e.recipe.job.link fs = .ok k ∧ k.fresh = .ok a ∧ Nonempty (Checked k.image e.recipe.job l l a b) := by
  obtain ⟨made,a,_,linked,same⟩ := native used
  refine ⟨made,?_⟩
  simp only [policy] at same
  obtain ⟨l,left,h⟩ := bind_read same
  obtain ⟨r,right,h⟩ := bind_read h
  obtain ⟨k,planned,h⟩ := bind_read h
  obtain ⟨checked,_,_⟩ := bind_read h
  rw [left] at right
  cases right
  change (e.recipe.job.link (e.recipe.scope fs)).bind Link.fresh = .ok a at linked
  rw [planned] at linked
  exact ⟨l,k,a,uses left,linked_alike planned,linked,⟨checked⟩⟩

end LinkHistoryClients.Planned
