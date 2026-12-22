import Aarch64Encoding

/-! A set destination register, the immediate -4 and both thunk forms. -/
open Aeneas Aeneas.Std Result bald_aarch64_encoding
namespace AdrCases

def value (r : Result Std.U32) : Option Nat :=
  match r.match with
  | .ok x => some x.val
  | _ => none

def words (r : Result (Array Std.U32 7#usize)) : Option (List Nat) :=
  match r.match with
  | .ok x => some (x.val.map (·.val))
  | _ => none

def AdrKept := value (patch_adr 1#u32 0#i64)
def AdrSign : Option Int :=
  match (adr_immediate 0xffffe0#u32).match with
  | .ok x => some x.val
  | _ => none
def ThunkPart := words (thunk.xo_words 0#u64 0x10000#u64 false)
def ThunkBase := words (thunk.xo_words 0#u64 16#u64 true)

end AdrCases
