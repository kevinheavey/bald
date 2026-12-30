import OrdinaryOrder
import SectionCourse

/-! Storing the zeros of `.data.rel.ro` before a GOT is a step of the output sections (`SectionCourse.Step`): no section moves its contents, and none is new. -/
open Aeneas Aeneas.Std Result bald_layout_assign_section_order
namespace StoredZeros
open OrdinaryOrder
open SectionCourse (Sec Step Grown)
section
variable {σ : Type} [Foreign σ]

/-- The plain view of a section. -/
def sec (s : Section σ) : Sec := ⟨s.name.val.map (·.val),s.size.val,s.align.val,s.flags.val,s.sh_type.val⟩

theorem zeros_step {outs outs' : List (Section σ)} (h : Stored outs outs') : Step (outs.map sec) (outs'.map sec) (fun _ => 0) [] := by
  rcases h with rfl|⟨j,s,at_,zero,-,rfl⟩
  · exact .same _
  refine ⟨fun k x is => ?_,fun k x le is => absurd (List.getElem?_eq_some_iff.mp is).1 (by simpa using le)⟩
  obtain ⟨y,there,rfl⟩ := Option.map_eq_some_iff.mp (show (outs[k]?).map sec = some x by simpa using is)
  by_cases e : j = k
  · subst e
    obtain rfl := Option.some.inj (at_.symm.trans there)
    refine ⟨sec {s with sh_type := 1#u32},by simp [(List.getElem?_eq_some_iff.mp at_).1],rfl,by simp [sec],Nat.dvd_zero _,⟨Nat.dvd_refl _,id⟩,fun _ _ => rfl,fun z => absurd z (by simp [sec]),fun n => ?_⟩
    exact absurd ((congrArg UScalar.val zero).symm.trans n) (by simp)
  · exact ⟨sec y,by simp [List.getElem?_set_ne e,there],.same _⟩

end

/-- Nothing of the options matters here. -/
inductive World : Type
local instance : Foreign World := by constructor <;> exact Unit

def zeros (type_ : Std.U32) : Section World :=
  ⟨Array.to_slice (Array.make 12#usize [46#u8,100#u8,97#u8,116#u8,97#u8,46#u8,114#u8,101#u8,108#u8,46#u8,114#u8,111#u8]),3#u64,type_,none,8#u64,24#u64,0#u64,0#u64,(),(),0#u16,0#u16,(),true,(),()⟩

/-- A `.data.rel.ro` of 24 zero bytes gets them stored in such a step. -/
theorem example_zeros : Step [sec (zeros 8#u32)] [sec (zeros 1#u32)] (fun _ => 0) [] :=
  zeros_step (outs := [zeros 8#u32]) (outs' := [zeros 1#u32]) (.inr ⟨0,_,rfl,rfl,rfl,rfl⟩)

#print axioms zeros_step
#print axioms example_zeros
end StoredZeros
