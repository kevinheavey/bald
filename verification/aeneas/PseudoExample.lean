import PseudoField

/-! A field of 32 bits that the MinGW runtime will correct. The table lists it, so the assumptions of `narrow_exact` hold. -/
open Aeneas Aeneas.Std Result bald_pe_pseudo_reloc
namespace PseudoExample

def entry (site : PseudoField.Site) (offset : Std.U64) : Entry := ⟨site,(Array.make 1#usize [120#u8]).to_slice,offset,32#u32⟩
def table : Table :=
  { entries := .from [entry (0#usize,0#usize,2#usize) 8#u64,entry (0#usize,2#usize,0#usize) 0#u64] (by simp; scalar_tac)
    runtime_relocator_known := true, relocator_reference := none, loader := none, record := none }
def file : Slice Std.U8 := .from [7#u8,4#u8,0#u8,0#u8,0#u8,9#u8] (by simp; scalar_tac)
def field : bald_pe_reloc_field.RelocInput := ⟨false,0x8664#u16,1#usize,2#u16,0x1000#u64,none,none,0x2004#u64,0x400000#u64⟩

/-- **The field gets the address of the slot and what it held**, and a base relocation. -/
theorem corrected : ∃ after moved, Table.apply_narrow_address table file field (0#usize,2#usize,0#usize) (alloc.vec.Vec.new _) = ok (.Ok true,after,moved) ∧
    after.val = [7#u8,4#u8,16#u8,64#u8,0#u8,9#u8] ∧ moved.val = [(0x2004#u64,3#u16)] := by
  obtain ⟨r,after,moved,run,_,_,is⟩ := PseudoField.narrow_exact table (by simp [table,entry,PseudoField.rank]) file field (0#usize,2#usize,0#usize) (alloc.vec.Vec.new _)
    (by simp; scalar_tac)
  obtain ⟨rfl,⟨v,sum,file_⟩,list⟩ := is ⟨rfl,.inl ⟨rfl,rfl⟩,entry (0#usize,2#usize,0#usize) 0#u64,by simp [table],rfl⟩ (by simp [field,file])
  obtain rfl : v = 0x401004#u32 := UScalar.eq_of_val_eq (by rw [sum]; with_unfolding_all rfl)
  exact ⟨after,moved,run,by rw [file_]; with_unfolding_all rfl,list⟩

#print axioms corrected
end PseudoExample
