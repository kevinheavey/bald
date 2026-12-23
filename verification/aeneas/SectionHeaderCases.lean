import OutputSectionHeaders

/-! Section names and headers of a small file: one section, the symbol tables and the names. -/
open Aeneas Aeneas.Std Result
namespace SectionHeaderCases
open bald_output_section_headers

instance : Foreign Unit where
  function0 := fun _ n => ok (.Ok ⟨n,0#u32,0#u32,none,0#u32,0#u32⟩)
  function1 := fun _ _ _ _ => ok (0#u32,0#u32,0#u64)

def text : bald_layout_merge_types.OutputSection :=
  { «name» := .from [46#u8,116#u8] (by simp; scalar_tac), flags := 6#u64, sh_type := 1#u32, script_command := none, align := 16#u64,
    size := 5#u64, entsize := 0#u64, addr := 0x401008#u64, lma := 0x401008#u64, offset := 0x1008#u64, rank := 0#u16, mbind_node := 0#u16,
    inputs := 0#u8, script_name_primary := false, backend_metadata := 0#u8, script_input_policy := 0#u8 }

def order : Slice bald_layout_merge_types.OutputSectionId := .from [0#u32] (by simp; scalar_tac)

def layout (relocs : List bald_layout_types.OutputRelocationSection) (h : relocs.length ≤ Std.Usize.max) : TailLayout :=
  { arch := .X86_64, lld := false, dynamic_tables := none, plt_relocations := none, outsecs := .from [text] (by simp; scalar_tac),
    order := order, emit_relocs := .from relocs h, link_order_targets := Slice.new _, verneed_count := 0#usize, verdef_count := 0#usize }

def tables : SymbolTables :=
  { symtab_off := 0x1010#u64, symtab_size := 24#u64, strtab_off := 0x1028#u64, strtab_size := 1#u64, first_global := 1#u32 }

def strings := section_names (layout [] (by simp)).outsecs order true

/-- The first bytes of the name table, and where each name starts. -/
def SectionStrings : Option (List Nat × List Nat × Option Nat × Option Nat × Nat) :=
  match strings.match with
  | .ok n => some ((n.bytes.val.take 12).map (·.val),n.offsets.val.map (·.val),n.symtab.map (·.val),n.strtab.map (·.val),n.shstrtab.val)
  | _ => none

/-- Where the names and the headers go, and the size of the file. -/
def SectionOffsets : Option (Nat × Nat × Nat) :=
  match (do let n ← strings; let p ← SectionNames.headers n 0x1029#u64 1#u64 false
            let s ← SectionHeaderPlan.file_size p .X86_64 0x1010#u64 1#usize; ok (p,s)).match with
  | .ok (p,s) => some (p.shstrtab_off.val,p.shoff.val,s.val)
  | _ => none

/-- Kind, address, offset, `sh_link` and `sh_info` of each header, when the section has the relocations of another. -/
def SectionTable : Option (List (Nat × Nat × Nat × Nat × Nat)) :=
  match (do let n ← strings; let p ← SectionNames.headers n 0x1029#u64 1#u64 false
            headers (σ := Unit) (layout [⟨0#u32,0#u32,()⟩] (by simp; scalar_tac)) p tables).match with
  | .ok (.Ok rows) => some (rows.val.map fun r => (r.sh_type.val,r.sh_addr.val,r.sh_offset.val,r.sh_link.val,r.sh_info.val))
  | _ => none

/-- The bytes between the names and the headers, in a file part that held 7s. -/
def SectionPadding : Option (List Nat) :=
  match (do let n ← strings; let p ← SectionNames.headers n 0x1029#u64 1#u64 false
            let (_,t) ← write (σ := Unit) (.from (List.replicate 400 7#u8) (by rw [List.length_replicate]; scalar_tac)) 0x1010#u64 (layout [] (by simp)) p tables
            ok ((t.val.drop (p.shstrtab_off.val - 0x1010 + p.shstrtab.val.length - 1)).take
              (p.shoff.val - p.shstrtab_off.val - p.shstrtab.val.length + 2))).match with
  | .ok b => some (b.map (·.val))
  | _ => none

end SectionHeaderCases
