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

end MachoChainCases
