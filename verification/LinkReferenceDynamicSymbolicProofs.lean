import LinkReferenceDynamicVisibilityProofs
import LinkReferenceDynamicCompare

/-! Internal binding and visibility to other objects are independent.
Check this in the emitted ELF and in a second layout. -/
namespace LinkReference.Dynamic.LocalBinding
open Relr.Dynamic

variable {b : ByteArray} {mode : LocalBinding} {o : Dso}

theorem decoded (ok : mode.Matches o) {s : Relr.Dynamic.Symbol} (mem : s ∈ o.symbols) :
    s.symbolic = (mode == .all) := by
  obtain ⟨⟨i,x⟩,_,rfl⟩ := List.mem_map.mp mem
  exact ok.1

/-- A matching self definition wins even with earlier objects of the
same name in the search scope. A global lookup from another object
continues to use that other object's policy. -/
theorem selfFirst (ok : LocalBinding.all.Matches o) {s t : Relr.Dynamic.Symbol}
    (mem : s ∈ o.symbols) (scope : List Relr.Dynamic.Symbol)
    (own : Offers scope s s.owner t) :
    search false scope s = some t ∧
    (s.visibility = 0 → s.bindLocal = false → resolve scope s = some t.addr) := by
  have first := symbolic_priority scope s t (decoded ok mem) own
  exact ⟨(selected_iff ..).mpr first,fun vis ext => preempted vis ext first⟩

end LinkReference.Dynamic.LocalBinding
