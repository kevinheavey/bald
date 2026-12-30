import OutputDynRecords

/-! Observations of the relocations for words of the GOT: with addresses in the file, and for thread-local variables. -/
open Aeneas Aeneas.Std Result bald_output_dyn_records bald_output_dyn_records.bald_got_key
namespace GotRecordsCases

def slice {T : Type} (l : List T) (h : l.length ≤ 256 := by decide) : Slice T := Slice.from l (by scalar_tac)

-- Which foreign types and functions there are depends on the rest of the workspace.
set_option linter.unusedTactic false in
instance : Foreign Unit := by
  constructor
  all_goals intros
  all_goals exact Unit
set_option linter.unusedTactic false in
/-- Another crate knows the dynamic symbol 5 and the address 0x3010. A relocation is 24 sevens. -/
instance : Calls Unit := by
  constructor
  all_goals first
    | exact fun (_ : bald_layout_types.DynsymMap) (_ : bald_input_types.GlobalId) => ok 5#u32
    | exact fun (_ : GotTarget) _ _ => ok 0x3010#u64
    | exact fun (_ : Slice bald_input_types.GlobalId) (_ : Std.Usize) => ok (.Sparse ⟨[]⟩)
    | exact fun _ _ (_ : GotTarget) => ok false
    | exact (ok 0#u8 : Result Std.U8)
    | exact fun _ _ _ (_ : bald_input_types.InputSymbolId) => ok none
    | exact fun _ _ _ (_ : bald_input_types.GlobalId) => ok none
    | exact fun _ _ _ (_ : GotTarget × Std.I64) => ok (.Ok none)
    | exact fun _ x => ok x
    | exact fun _ _ => ok (slice (List.replicate 24 7#u8))
    | intros; exact fail .panic

/-- Every table is empty, every number zero and every condition false. -/
macro "blank" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none
  | exact alloc.vec.Vec.new _ | exact Slice.from [] (by simp) | exact "" | exact Array.repeat _ (0#u64) | exact Array.repeat _ (0#u32)
  | exact Array.repeat _ none | exact id | constructor!)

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
  resolution := by blank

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
  resolution := by blank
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

/-- A file of 160 zeros after `write_relative` from 16 on, as runs of the same byte. The GOT has two words with addresses, and between them one for a thread-local variable. -/
def relatives (relr : Bool) : Option (List (Nat × Nat)) :=
  let table := (slots 4#u8 [] false).got
  let word (g : Std.U32) : GotEntry := .Addr (.Global g)
  let layout : context.RelocationLayout (σ := Unit) := { (by blank : context.RelocationLayout (σ := Unit)) with
    arch := .X86_64, got_addr := 0x4000#u64, global_flags := slice [4#u8,4#u8],
    got := { table with entries := .from [(word 0#u32,0#u64),(.TpOff (.Global 0#u32),8#u64),(word 1#u32,16#u64)] (by scalar_tac) } }
  let dynamic : context.RelocationInfo (σ := Unit) := { (by blank : context.RelocationInfo (σ := Unit)) with relr_dyn_sec := if relr then some 0#u32 else none }
  let names : bald_resolve_types.Resolution (σ := Unit) := { (by blank : bald_resolve_types.Resolution (σ := Unit)) with values := .from [0x1000#u64,0x2000#u64] (by scalar_tac) }
  let out : bald_parallel_write.image.ImageMut := ⟨{ (by blank : bald_parallel_write.SharedMut Std.U8) with ptr := slice (List.replicate 160 0#u8) (by simp) }⟩
  match (got.write_relative out (slice []) names layout dynamic () 16#usize).match with
  | .ok (.Ok (),out,_) => some (out.bytes.ptr.val.foldr (fun b l => match l with | (c,n) :: l => if c = b.val then (c,n+1) :: l else (b.val,1) :: (c,n) :: l | [] => [(b.val,1)]) [])
  | _ => none
/-- Both words. -/
def GotRelativeEach := relatives false
/-- The packed table has them. -/
def GotRelativePacked := relatives true

end GotRecordsCases
