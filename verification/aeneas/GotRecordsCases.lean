import OutputDynRecords

/-! Observations of the relocations for words of the GOT: with addresses in the file, and for thread-local variables. -/
open Aeneas Aeneas.Std Result bald_output_dyn_records bald_output_dyn_records.bald_got_key
namespace GotRecordsCases

instance : Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩
instance : Calls Unit := ⟨fun _ x => ok x,fun _ _ _ _ => ok none,fun _ _ _ _ => ok none,fun _ _ => ok 5#u32,fun _ _ _ => ok false,ok 0#u8,fun _ _ _ => ok 0x3010#u64,fun _ _ _ _ => ok (.Ok none)⟩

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

/-- A shared library whose block starts at 0x3000. Name 0 has the dynamic symbol 5, and name 1 is a variable at 0x3010. -/
def threads (plt apart : Bool) : tls.Slots (σ := Unit) where
  got := (slots 0#u8 [] false).got
  flags := .from [1#u8,0#u8] (by scalar_tac)
  dynsyms := .Sparse ⟨[]⟩
  resolution := ()
  symbols := .from [] (by simp)
  module := ⟨true,true,0x3000#u64,0#u64,0#u64⟩
  kinds := ⟨18#u32,16#u32,17#u32,36#u32⟩
  plt := plt
  apart := apart

/-- The symbol, the type and the addend of each relocation. -/
def listed (s : tls.Slots (σ := Unit)) (entry : GotEntry) : Option (List (List Int)) := match (s.records entry).match with
  | .ok (.Ok r) => some (r.val.filterMap fun x => x.map fun x => [x.info.val/2^32,x.info.val%2^32,x.addend.val])
  | _ => none

def TlsRecordOwn : Option (List (List Int)) := listed (threads false false) (.TpOff (.Global 1#u32))
def TlsRecordPair : Option (List (List Int)) := listed (threads false false) (.TlsIndex (.Global 0#u32))
def TlsRecordRound : Option (List (List Int)) := listed (threads true true) (.TlsIndex (.Global 0#u32))
def TlsRecordLater : Option (List (List Int)) := listed (threads false true) (.TlsDesc (.Global 0#u32))
def TlsRecordNegated : Option (List (List Int)) := listed (threads false false) (.NegTpOff (.Global 1#u32))

end GotRecordsCases
