import OutputNotes

/-! The notes of a file with a memory tagging note and a build ID, in sections that hold other bytes first. -/
open Aeneas Aeneas.Std Result
namespace NoteCases
open bald_output_notes

instance : Foreign Unit where
  function0 := fun v _ _ _ => ok v

def section_ (kind : Std.U32) (offset : Std.U64) : bald_layout_merge_types.OutputSection :=
  { «name» := Slice.new _, flags := 2#u64, sh_type := kind, script_command := none, align := 4#u64,
    size := 64#u64, entsize := 0#u64, addr := 0#u64, lma := 0#u64, offset := offset, rank := 0#u16, mbind_node := 0#u16,
    inputs := 0#u8, script_name_primary := false, backend_metadata := 0#u8, script_input_policy := 0#u8 }

def layout (kind : Std.U32) : NoteLayout :=
  { lld := false, outsecs := .from [section_ 7#u32 0x100#u64,section_ kind 0x200#u64] (by simp; scalar_tac), gnu_property := none,
    riscv_attributes := none, package := none, memtag := some ⟨0#u32,5#u32⟩, build_id := some ⟨1#u32,20#usize⟩, arch := .X86_64 }

def pieces (kind : Std.U32) : Option (List (Nat × List Nat)) :=
  match (notes (σ := Unit) (layout kind) (.from [(0#u32,8#u64,40#u64)] (by simp; scalar_tac))).match with
  | .ok ps => some (ps.val.map fun q => (q.1.val,q.2.val.map (·.val)))
  | _ => none

/-- Where each note goes, and how it starts. -/
def NotePlaces : Option (List (Nat × List Nat)) := (pieces 7#u32).map (·.map fun q => (q.1,q.2.take 5))

/-- The header of the note for a build ID of 20 bytes. -/
def NoteIdentity : Option (List Nat) := (pieces 7#u32).bind fun ps => ps.getLast?.map (·.2)

/-- A section without bytes in the file gets no note. -/
def NoteEmpty : Option (List Nat) := (pieces 8#u32).map (·.map (·.1))

end NoteCases
