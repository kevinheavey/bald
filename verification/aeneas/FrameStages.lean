import BaldStageOutput
import FrameMap

/-! The load plan that `FrameMap` needs, from the claims about the stages. -/
open bald_output_apply_types LinkReference Relr.Mapping BaldStage
namespace FrameStages
variable {σ : Type} [Foreign σ]

/-- The addresses that Bald assigns give every finished file a load map that the reader of unwind sections accepts. -/
theorem planned {d : Demand} {raw : List ByteArray} {m : Match} {s : Sections} {a : Addresses} {t : Target} {g : Plan}
    {b : ByteArray} (addressed : Addressed d raw m s a t g) (table : Table a b) (room : a.finish ≤ b.size)
    (small : b.size ≤ limit) : FrameMap.Planned b := by
  constructor
  · intro h hm load
    have : h ∈ a.segments.map program := by rw [← table.loaded]; exact List.mem_filter.mpr ⟨hm,by simp [load]⟩
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp this
    have ok := addressed.segments s hs
    have := ok.file; have := ok.room; have := ok.low
    simp only [limit] at small
    refine decide_eq_true ?_
    simp only [program,limit]
    omega
  · rw [table.loaded]
    have loads_ : ∀ h ∈ a.segments.map program, h.segment.kind = 1 := by
      intro h hm
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hm
      rfl
    refine addressed.order.imp_of_mem fun {h k} hm km next => ?_
    obtain ⟨apart,files⟩ := next (loads_ h hm) (loads_ k km)
    refine ⟨?_,files⟩
    rcases apart with above | shared
    · exact Nat.le_trans (up_spec _).1 above
    · exact shared.2.1

#print axioms planned
end FrameStages
