import OrdinaryRoute
import OrdinaryRouteCases

/-! The link of `OrdinaryRouteCases` gets the default layout and keeps its addresses, unless a script placed its sections. -/
open Aeneas Aeneas.Std Result bald_layout_assign_addresses
open OrdinaryRoute OrdinaryRouteCases
namespace OrdinaryRouteExample

def segments : alloc.vec.Vec bald_layout_placement.Segment := ⟨.from [segment] (by scalar_tac)⟩

theorem plain : Plain (inputs false) (alloc.vec.Vec.deref segments) where
  script := rfl
  starts := Slice.from_val _ _
  rodata := rfl
  ldata := rfl
  gnu := rfl
  headers := rfl
  relro := rfl
  magic := rfl
  separate := by simp [inputs]
  first := ⟨segment,by simp [segments,alloc.vec.Vec.deref,alloc.vec.Vec.val],by decide +kernel⟩

/-- The driver takes the addresses that `assign` returned, and what the link has for a script stays empty. -/
theorem taken : ∃ r s w, ordinary.route (inputs false) false (.from [] (by scalar_tac)) segments bytes = ok (some (.Ok r),.from [] (by scalar_tac),s,w) ∧
    r.vaddr = 20480#u64 ∧ r.file_data_end = 12288#u64 := by
  let o : bald_layout_default_addresses.Options := ⟨(link (inputs false)).base,(link (inputs false)).headers,⟨(link (inputs false)).page,(link (inputs false)).relro_page⟩,
    (link (inputs false)).separate,(link (inputs false)).relro,(link (inputs false)).reserved,(link (inputs false)).word,(link (inputs false)).apart,(link (inputs false)).now⟩
  obtain ⟨r,run,kept⟩ := (addresses_route (inputs false) o (.from [] (by scalar_tac)) (.from [] (by scalar_tac)) segments bytes
    (result := .Ok ⟨o.base,segments,20480#u64,12288#u64,⟨8192#u64,8192#u64,4096#u64⟩⟩) rfl).1 _ rfl ⟨_,rfl⟩ ⟨_,rfl⟩ fun _ _ => ⟨_,rfl⟩
  obtain ⟨s,w,go⟩ := (link_route (inputs false) false _ segments bytes rfl).2 rfl plain o _ _ rfl run
  exact ⟨r,s,w,go,kept.memory,kept.file⟩

/-- With a script that placed the sections, nothing changes. -/
theorem left : ordinary.route (inputs false) true (.from [] (by scalar_tac)) segments bytes = ok (none,.from [] (by scalar_tac),segments,bytes) :=
  (link_route (inputs false) true _ segments bytes rfl).1 (.inl rfl)

#print axioms taken
#print axioms left
end OrdinaryRouteExample
