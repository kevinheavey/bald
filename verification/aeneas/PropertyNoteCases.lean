import OutputContent

/-! The note that Bald writes for two merged properties, the processor features and the level of x86-64 that the program needs. -/
open Aeneas Aeneas.Std Result
namespace PropertyNoteCases
open bald_output_content bald_output_notes

def section_ : bald_layout_merge_types.OutputSection :=
  { «name» := Slice.new _, flags := 2#u64, sh_type := 7#u32, script_command := none, align := 8#u64,
    size := 64#u64, entsize := 0#u64, addr := 0#u64, lma := 0#u64, offset := 0x200#u64, rank := 0#u16, mbind_node := 0#u16,
    inputs := 0#u8, script_name_primary := false, backend_metadata := 0#u8, script_input_policy := 0#u8 }

def property (kind value : Std.U32) : bald_layout_records.GnuProperty := ⟨kind,value,0#u32,.Word,0#u64⟩

def piece : Option (List Nat) :=
  match (properties_note .X86_64 ⟨.from [section_] (by simp; scalar_tac),Slice.new _⟩
    (some ⟨0#u32,.from [property 0xc0000002#u32 3#u32,property 0xc0008002#u32 1#u32] (by simp; scalar_tac)⟩)).match with
  | .ok (some q) => some (q.2.val.map (·.val))
  | _ => none

/-- The header: the size of the name, that of the properties, the type and "GNU". -/
def PropertyNoteHead : Option (List Nat) := piece.map (·.take 16)
/-- The first property: its type, the size of its value, and the value. -/
def PropertyNoteWord : Option (List Nat) := piece.map fun l => (l.drop 16).take 12
/-- The second property follows the padding of the first. -/
def PropertyNotePad : Option (List Nat) := piece.map fun l => (l.drop 32).take 4

end PropertyNoteCases
