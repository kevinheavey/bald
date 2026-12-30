import Addressed

/-! Whether a program keeps PT_PHDR: its headers end at 0x318, and the first LOAD either holds them or starts behind them. -/
open Aeneas Aeneas.Std Result bald_layout_section_overlap
namespace AddressedExample

def load (offset : Std.U64) : bald_layout_placement.Segment := ⟨4#u32,0#usize,0#usize,offset,offset,offset,0x400#u64,0x400#u64,0x1000#u64⟩
def one (offset : Std.U64) : Slice bald_layout_placement.Segment := .from [load offset] (by simp; scalar_tac)

theorem one_ (offset : Std.U64) : (one offset).val = [load offset] := Slice.from_val _ _

/-- **The headers are in memory.** -/
theorem held : header_table (one 0#u64) (64#u64,0x318#u64) (true,false) 13#u64 = ok (true,13#u64) := by
  obtain ⟨b,n,run,count,is⟩ := Addressed.table_mapped (one 0#u64) 64#u64 0x318#u64 true false 13#u64 (by decide) (by rw [one_]; decide +kernel)
  obtain rfl := is.mpr ⟨rfl,.inr ⟨load 0#u64,by rw [one_]; simp,by unfold Addressed.Maps; decide +kernel⟩⟩
  rw [run,(UScalar.eq_of_val_eq count : n = 13#u64)]

/-- **They aren't**, so PT_PHDR goes. -/
theorem dropped : header_table (one 0x1000#u64) (64#u64,0x318#u64) (true,false) 13#u64 = ok (false,12#u64) := by
  obtain ⟨b,n,run,count,is⟩ := Addressed.table_mapped (one 0x1000#u64) 64#u64 0x318#u64 true false 13#u64 (by decide) (by rw [one_]; decide +kernel)
  have no : b = false := by
    cases b with
    | false => rfl
    | true =>
      obtain ⟨-,r | ⟨s,mem,lo,-⟩⟩ := is.mp rfl
      · cases r
      · rw [one_] at mem
        obtain rfl := List.mem_singleton.mp mem
        exact absurd lo (by decide +kernel)
  subst no
  rw [run,(UScalar.eq_of_val_eq count : n = 12#u64)]

#print axioms held
#print axioms dropped
end AddressedExample
