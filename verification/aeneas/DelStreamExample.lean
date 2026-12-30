import DelStream

/-! Code of which two ranges are deleted, 4 bytes at 8 and 2 bytes at 12, and an instruction at 20 with another base register. -/
open Aeneas Aeneas.Std Result bald_layout_placement
open DelMath DelTable DelStream
namespace DelStreamExample

def table : SectionDels where
  dels := .from [(8#u32,4#u32),(12#u32,2#u32)] (by simp; scalar_tac)
  cum := .from [0#u32,4#u32,6#u32] (by simp; scalar_tac)
  rebase := .from [(20#u32,.RiscvTp)] (by simp; scalar_tac)

theorem dels_ : table.dels.val = [(8#u32,4#u32),(12#u32,2#u32)] := by simp [table]
theorem cum_ : table.cum.val = [0#u32,4#u32,6#u32] := by simp [table]
theorem rebase_ : table.rebase.val = [(20#u32,.RiscvTp)] := by simp [table]

theorem good : Good table where
  proper := by
    unfold ranges; rw [dels_]
    exact ⟨by unfold Apart; decide +kernel,by decide +kernel⟩
  sums := by
    unfold ranges Sums; rw [dels_,cum_]
    refine ⟨rfl,fun k h => ?_⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 := by simp at h; omega
    rcases this with rfl | rfl | rfl <;> decide +kernel +revert
  sites := by rw [rebase_]; simp
  room := by rw [dels_]; simp; scalar_tac
  room' := by rw [rebase_]; simp; scalar_tac

/-- **Offset 13 is deleted and 14 is not.** -/
theorem erased_ : SectionDels.erased table 13#u64 = ok true ∧ SectionDels.erased table 14#u64 = ok false := by
  obtain ⟨a,run,is⟩ := erased_exact table good 13#u64
  obtain ⟨b,run',is'⟩ := erased_exact table good 14#u64
  constructor
  · obtain rfl := is.mpr (.inl ⟨(12,2),by unfold ranges; rw [dels_]; decide +kernel,by decide,by decide⟩)
    exact run
  · cases b with
    | false => exact run'
    | true =>
      exfalso
      rcases is'.mp rfl with ⟨e,mem,lo,hi⟩ | ⟨s,mem,at_⟩
      · unfold ranges at mem; rw [dels_] at mem
        have all_ : ∀ e ∈ ([(8#u32,4#u32),(12#u32,2#u32)].map DelTable.num),¬(e.1 ≤ 14 ∧ 14 < e.1+e.2) := by decide +kernel
        exact all_ e mem ⟨lo,hi⟩
      · rw [rebase_] at mem
        obtain rfl := List.mem_singleton.mp mem
        exact absurd at_ (by decide)

/-- **No edit comes before the first one**, at 8 or earlier. -/
theorem first_ : ∃ v, SectionDels.first_edit table = ok (some v) ∧ v.val ≤ 8 := by
  obtain ⟨o,run,-,all_⟩ := first_edit_exact table good
  obtain ⟨v,rfl,le⟩ := all_ 8 (.inl ⟨(8,4),by unfold ranges; rw [dels_]; decide +kernel,by decide,by decide⟩)
  exact ⟨v,run,le⟩

/-- **The relocation at 20 moves to 14**, and its instruction has another base register. -/
theorem moved : ∃ r r', SectionDels.remapper table = ok r ∧ SectionRemapper.relocation r 20#u64 = ok ((14#u64,false,some .RiscvTp),r') := by
  obtain ⟨r,run,follows,same⟩ := remapper_exact table good
  obtain ⟨v,b,r',go,moves,starts,-,-⟩ := relocation_exact r follows 20#u64
  rw [same] at go moves starts
  have gone : removed (ranges table.dels) 20 = 6 := by unfold ranges; rw [dels_]; decide +kernel
  have moves : v.val + removed (ranges table.dels) 20 = 20 := moves
  obtain rfl : v = 14#u64 := UScalar.eq_of_val_eq (by show v.val = 14; omega)
  have none_ : ¬Starts (ranges table.dels) 20 := by
    rintro ⟨e,mem,at_⟩
    unfold ranges at mem; rw [dels_] at mem
    have all_ : ∀ e ∈ ([(8#u32,4#u32),(12#u32,2#u32)].map DelTable.num),e.1 ≠ 20 := by decide +kernel
    exact all_ e mem at_
  obtain rfl : b = false := by simpa using mt starts.mp none_
  have kind : Kind table.rebase 20 = some .RiscvTp := by unfold Kind; rw [rebase_]; rfl
  exact ⟨r,r',run,go.trans (by rw [show (20#u64 : Std.U64).val = 20 from rfl,kind])⟩

/-- Ends of a symbol keep their order. -/
theorem ordered : ∃ x y, SectionDels.remap_boundary table 10#u64 = ok x ∧ SectionDels.remap_boundary table 16#u64 = ok y ∧ x.val ≤ y.val :=
  remap_boundary_mono table good 10#u64 16#u64 (by decide)

#print axioms erased_
#print axioms first_
#print axioms moved
#print axioms ordered
end DelStreamExample
