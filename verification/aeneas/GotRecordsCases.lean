import OutputDynRecords

/-! Observations of the relocations for words of the GOT with addresses in the file. -/
open Aeneas Aeneas.Std Result bald_output_dyn_records bald_output_dyn_records.bald_got_key
namespace GotRecordsCases

instance : Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩
instance : Calls Unit := ⟨fun _ x => ok x,fun _ _ _ _ => ok none,fun _ _ _ _ => ok none,fun _ _ _ => ok false,ok 0#u8,fun _ _ _ _ => ok (.Ok none)⟩

/-- An entry of a table with one sum: the address of name 0 and 8 more. -/
def later : GotEntry := .AddrAt 7#u32 ⟨0#u32,0#u32⟩

/-- One name with the address 0x1000 and these flags. -/
def slots (flags : Std.U8) (imports : List Std.U32) (packed : Bool) : got.Slots (σ := Unit) where
  arch := .X86_64
  got := ⟨⟨[]⟩,none,alloc.vec.Vec.new _,0#u64,8#u64,0#u64,false,false,0#u32,some ⟨⟨[]⟩,⟨[(later,.Global 0#u32,8#i64)]⟩⟩,none⟩
  files := .from [] (by simp)
  symbols := .from [] (by simp)
  globals := .from [0x1000#u64] (by scalar_tac)
  flags := .from [flags] (by scalar_tac)
  iplt := ⟨⟨[]⟩,alloc.vec.Vec.new _,⟨[]⟩,⟨[]⟩⟩
  placements := .from [] (by simp)
  merged := (.from [] (by simp),.from [] (by simp))
  imports := .Sparse ⟨imports⟩
  packed := packed
  tags := ()
  resolution := ()

/-- The address of the relocation, or 0 without one. -/
def shown (s : got.Slots (σ := Unit)) (entry : GotEntry) : Option Nat := match (s.recorded entry).match with
  | .ok (.Ok r) => some (r.elim 0 (·.val))
  | _ => none

def GotRecordPacked : Option Nat := shown (slots 4#u8 [] true) (.Addr (.Global 0#u32))
def GotRecordImport : Option Nat := shown (slots 4#u8 [0#u32] false) (.Addr (.Global 0#u32))
def GotRecordFixed : Option Nat := shown (slots 0#u8 [] false) (.Addr (.Global 0#u32))
def GotRecordAddend : Option Nat := shown (slots 4#u8 [] false) later

end GotRecordsCases
