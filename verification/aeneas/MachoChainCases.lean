import MachoChainEncoding

/-! Pointer words, links and import records with a fault in one field. -/
open Aeneas Aeneas.Std Result bald_macho_chain_encoding
namespace MachoChainCases

def value (r : Result (core.result.Result Std.U64 Unfit)) : Option Nat :=
  match r.match with
  | .ok (.Ok x) => some x.val
  | _ => none

def bytes (r : Result (alloc.vec.Vec Std.U8)) : Option (List Nat) :=
  match r.match with
  | .ok x => some (x.val.map (·.val))
  | _ => none

/-- A type name that C++ marks in its top byte. -/
def ChainTag := value (pack (.Rebase 0x8000000000000000#u64) 0#u64)
/-- An offset above the 43 bits of an arm64e word. -/
def ChainWide := value (pack_arm64e (.Rebase 0x80000000000#u64) none 0#u64)
/-- A signed pointer above the 32 bits that its word has. -/
def ChainSigned := value (pack_arm64e (.Rebase 0x100000000#u64) (some ⟨0#u8,0#u16,false⟩) 0#u64)
/-- An addend that only fits the import record. -/
def ChainAddend : Option Bool :=
  match (inline_bind_addend_fits false none 256#i64).match with
  | .ok x => some x
  | _ => none
/-- One stride too many for an arm64e word. -/
def ChainStride : Option Bool :=
  match (Stride.checked true 2048#u64).match with
  | .ok x => some x.isSome
  | _ => none
/-- A link of a bind on arm64e, whose word has the bind bit above it. -/
def ChainLink : Option (Nat × Nat) :=
  match (split_link 0x4008000000000001#u64 true).match with
  | .ok (p,l) => some (p.val,l.val)
  | _ => none
/-- An optional import from the main program. -/
def ImportOptional := bytes (imports.put_import (alloc.vec.Vec.new Std.U8) .Plain ⟨(-1)#i64,true,1#u32,0#i64⟩)
/-- The first library number that means something else in eight bits. -/
def ImportMany : Option Nat :=
  match (imports.ImportFormat.widen .Plain (Array.to_slice (Array.make 1#usize
    [⟨241#i64,false,1#u32,0#i64⟩]))).match with
  | .ok .Plain => some 1
  | .ok .Addend => some 2
  | .ok .Wide => some 3
  | _ => none

def segment : SegmentSpan := ⟨0#u64,4096#u64,0#u64⟩
def list {α : Type} (l : List α) (short : l.length ≤ Std.Usize.max) : Slice α := .from l short
def starts (l : List Std.U16) (short : l.length ≤ Std.Usize.max) : alloc.vec.Vec Std.U16 := .from l short

/-- Some bytes of a table. -/
def part (r : Result (Option (alloc.vec.Vec Std.U8))) (from_ n : Nat) : Option (List Nat) :=
  match r.match with
  | .ok (some x) => some (((x.val.drop from_).take n).map (·.val))
  | _ => none

/-- Two segments, the first without pointers. -/
def two := table.write_table 4096#u16 6#u16 (list [segment,segment] (by scalar_tac))
  (list [starts [] (by simp),starts [8#u16] (by scalar_tac)] (by scalar_tac)) (list [] (by simp)) (list [] (by simp))
/-- The positions of the two segments' records. -/
def TablePlace := part two 36 8
/-- The size of the only record. -/
def TableSize := part two 48 4
/-- The position of the names after a record with an addend. -/
def TableNames := part (table.write_table 4096#u16 6#u16 (list [] (by simp)) (list [] (by simp))
  (list [⟨1#i64,false,1#u32,5#i64⟩] (by scalar_tac)) (list [0#u8] (by scalar_tac))) 12 4

/-- The library number of a wide record that binds to any library. -/
def ImportRead : Option Int :=
  match (imports.read_import .Wide 0xfffe#u64 0#u64).match with
  | .ok x => some x.ordinal.val
  | _ => none
/-- A record's first word that stops being optional. -/
def ImportStrength : Option Nat :=
  match (imports.set_weak .Plain 769#u32 false).match with
  | .ok x => some x.val
  | _ => none
/-- Two pointers that share four bytes. -/
def RelinkOverlap : Option (List (Nat × Nat)) :=
  match (relink.link_page (list [(0#u64,0#u64),(4#u64,0#u64)] (by scalar_tac)) false 4096#u64).match with
  | .ok (.Ok _,x) => some (x.val.map fun w => (w.1.val,w.2.val))
  | _ => none
/-- The position of the names after a patch adds the first import. -/
def TablePatch := part (table.replace_imports (list (List.replicate 32 0#u8) (by scalar_tac)) 32#usize 32#usize .Plain
  (list [⟨1#i64,false,1#u32,0#i64⟩] (by scalar_tac)) (list [0#u8] (by scalar_tac))) 12 4

/-- The key in bit 49 of a stored pointer. -/
def ChainSigner : Option Nat := match (decode_auth 0x2000000000000#u64).match with
  | .ok (a,_) => some a.key.val
  | _ => none

end MachoChainCases
