import InputName

/-! Names read from a small string table. -/
open Aeneas Aeneas.Std Result
open bald_input_name
namespace NameLookupCases

def keys : NameHashKeys := Array.repeat 1026#usize 1#u64

/-- An empty name, `x` and an unterminated `yz`. -/
def table : Slice Std.U8 := Slice.from [0#u8,120#u8,0#u8,121#u8,122#u8] (by scalar_tac)

def found (offset : Std.U32) : Option (List Nat) :=
  match (c_str_hash2 keys table offset).match with
  | .ok (s,_,_) => some (s.val.map (·.val))
  | _ => none

/-- Whether the hash of the name at an offset is that of the bytes themselves. -/
def hashed (offset : Std.U32) (s : List Std.U8) (h : s.length ≤ Usize.max := by scalar_tac) : Option Bool :=
  match (c_str_hash2 keys table offset).match, (name_key keys (Slice.from s h)).match with
  | .ok (_,r,c), .ok (_,r',c') => some (r = r' ∧ c = c')
  | _, _ => none

def LookupBytes := found 1#u32
def LookupPast := found 5#u32
def LookupHash := hashed 1#u32 [120#u8]
def LookupLength := match (name_key keys table).match with | .ok (n,_,_) => some n.val | _ => none

/-- A name of three words has no fourth one. -/
def LookupWords := match (name_key keys (Array.to_slice (Array.repeat 24#usize 120#u8))).match with | .ok (n,_,_) => some n.val | _ => none

end NameLookupCases
