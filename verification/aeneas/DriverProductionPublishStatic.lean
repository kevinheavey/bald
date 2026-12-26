import DriverProductionPublishField
import DriverWritersStatic

/-!
Projection from the existing static writer interface. The two conclusions
of permissions are exactly the stage assumptions of publish and pc32.
They apply to every layout with the stated writer facts, independently
of selection, symbol resolution and success of a later stage.
-/
namespace DriverProductionPublish
open LinkRoutes DriverWriters

variable {p : Plan} {one : Content} {frames tables headers : Stores}

/-- In particular this accepts DriverWriters.staticFacts directly. -/
theorem permissions (facts : p.Facts (groups one [] frames tables headers))
    {old : ByteArray} (extent : old.size = p.size) :
    Apart (stages one frames tables headers) ∧
    DriverFreshZeros.Bounded old.size (stages one frames tables headers) := by
  rw [extent]
  refine ⟨facts.apart,?_⟩
  change DriverFreshZeros.Bounded p.size (order.map (groups one [] frames tables headers))
  intro w m
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp m
  exact facts.fits g

/-- Derive the same facts directly from placement of the stores.
This route needs neither Applied.fields nor a Ready hypothesis.
In particular a write in the unloaded input area must still precede
the symbol tables. -/
theorem fromZones {s : BaldStage.Sections} {a : BaldStage.Addresses}
    (checked : p.Checked) (rooms : Rooms p s a)
    (input : ∀ x ∈ one.inputs, BaldStage.inputZone s a x.1 ∨ a.finish ≤ x.1 ∧ x.1 < p.base)
    (frame : ∀ x ∈ frames, BaldStage.frameZone s a x.1)
    (note : ∀ x ∈ one.notes, ∃ k, (s.note = some k ∨ k ∈ s.metadata) ∧ BaldStage.Zone a k x.1)
    (tail : ∀ x ∈ tables, p.base ≤ x.1 ∧ x.1 < p.size)
    (front : ∀ x ∈ headers, x.1 < a.headers) :
    p.Facts (groups one [] frames tables headers) := by
  have ins : ∀ x ∈ one.inputs, p.input x.1 := by
    intro x m
    rcases input x m with z | ⟨lo,hi⟩
    · exact .inl (rooms.inputs _ z)
    · exact .inr ⟨rooms.finish ▸ lo,hi⟩
  have eh : ∀ x ∈ frames, p.Room .frames x.1 := fun x m => rooms.frames _ (frame x m)
  have notes : ∀ x ∈ one.notes, p.Room .notes x.1 := by
    intro x m
    obtain ⟨k,h,z⟩ := note x m
    exact rooms.notes k h _ z
  have elf : ∀ x ∈ headers, x.1 < p.front := fun x m => rooms.front ▸ front x m
  obtain ⟨le₁,le₂,le₃⟩ := checked.sorted
  refine ⟨checked,?_,preserves_of_mem ins,fun _ _ _ => rfl,preserves_of_mem eh,
    preserves_of_mem ?_,fun x m => Plan.bounds checked (notes x m),fun x m => (tail x m).1,elf⟩
  · intro g x m
    cases g with
    | inputs =>
      rcases ins x m with z | ⟨_,hi⟩
      · have := Plan.bounds checked z
        omega
      · omega
    | dynamic => contradiction
    | frames => have := Plan.bounds checked (eh x m); omega
    | notes => have := Plan.bounds checked (notes x m); omega
    | tables => exact (tail x m).2
    | headers => have := elf x m; omega
  · intro x m
    change x ∈ one.notes ++ tables ++ headers at m
    rcases List.mem_append.mp m with m | m
    · rcases List.mem_append.mp m with m | m
      · exact .inr (.inl (notes x m))
      · exact .inr (.inr (le₂.trans (tail x m).1))
    · exact .inl (elf x m)

/-- For the share itself a section-zone inclusion is sufficient.
The remaining input traces can include unloaded data. This exports
separation and bounds to pc32 without any claim about field contents. -/
theorem sharePermissions {s : BaldStage.Sections} {a : BaldStage.Addresses}
    {old : ByteArray} {src result : Aeneas.Std.Slice Aeneas.Std.U8}
    {offset : Nat} {prior rest : Stores} {ps : Apply.Pieces}
    (checked : p.Checked) (rooms : Rooms p s a) (extent : old.size = p.size)
    (writes : Apply.Stores src ps result)
    (trace : one.inputs = prior ++ contribution offset src ps ++ rest)
    (zone : ∀ i, offset ≤ i → i < offset + src.val.length → BaldStage.inputZone s a i)
    (other : ∀ x ∈ prior ++ rest, BaldStage.inputZone s a x.1 ∨ a.finish ≤ x.1 ∧ x.1 < p.base)
    (frame : ∀ x ∈ frames, BaldStage.frameZone s a x.1)
    (note : ∀ x ∈ one.notes, ∃ k, (s.note = some k ∨ k ∈ s.metadata) ∧ BaldStage.Zone a k x.1)
    (tail : ∀ x ∈ tables, p.base ≤ x.1 ∧ x.1 < p.size)
    (front : ∀ x ∈ headers, x.1 < a.headers) :
    Apart (stages one frames tables headers) ∧
    DriverFreshZeros.Bounded old.size (stages one frames tables headers) := by
  refine permissions (fromZones checked rooms ?_ frame note tail front) extent
  intro x mx
  rw [trace] at mx
  simp only [List.mem_append] at mx
  rcases mx with (m | m) | m
  · exact other x (List.mem_append_left _ m)
  · have h := interval writes x m
    exact .inl (zone _ h.1 h.2)
  · exact other x (List.mem_append_right _ m)

#print axioms sharePermissions
#print axioms permissions
#print axioms fromZones
end DriverProductionPublish
