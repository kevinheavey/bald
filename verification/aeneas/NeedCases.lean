import PeSectionPlacement

/-! Observations of what a section asks for. -/
open Aeneas Aeneas.Std Result bald_pe_section_placement
namespace NeedCases

instance : Foreign Unit where
  type0 := Slice bald_coff_types.SectionHeader

/-- All sections have the name `.text`, which gets slots. -/
instance : Calls Unit where
  function0 := ok
  function1 _ := ok (.from [46#u8,116#u8,101#u8,120#u8,116#u8] (by simp; scalar_tac))
  function2 _ _ := ok (.from [46#u8,116#u8,101#u8,120#u8,116#u8] (by simp; scalar_tac))

/-- A section with this size in the file and in memory, and these attributes. -/
def header (size extent flags : Std.U32) : bald_coff_types.SectionHeader := ⟨.repeat 8#usize 46#u8,extent,0#u32,size,0#u32,0#u32,0#u32,0#u16,0#u16,flags⟩

def object (sections : Slice bald_coff_types.SectionHeader) : bald_coff.CoffObject :=
  { «name» := "", origin := (), data := .from [] (by simp), header := ⟨0x8664#u16,1#u32,0#u32,0#u32,0#u32,0#u16,0#u16⟩, sections, selected_comdats := .new _, hotpatch_padding := 0#u32,
    lto_generated := false, lto_summary := none, symbols := (), ahead := (), symbol_records := .from [] (by simp), symbol_format := .Regular, defined_external_count := 0#usize,
    string_table_off := 0#usize, long_section_names := (), notes := (), directive_kinds := (), name_ids := (), markers := (), non_gnu := () }

/-- 4,096 bytes of zeros, on a multiple of 32: the power, and the room. -/
def NeedSize : Option (Nat × Nat) :=
  match (needs_of (σ := Unit) (object (.from [header 0#u32 4096#u32 0xc0600080#u32] (by simp; scalar_tac))) 0#usize false false false (false,false)).match with
  | .ok n => some (n.align.val,n.reserved.val)
  | _ => none
def NeedAlign := NeedSize

end NeedCases
