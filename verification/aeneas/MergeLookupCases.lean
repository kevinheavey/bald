import OutputApplyMerge

/-! Offsets in merged sections, looked up twice. -/
open Aeneas Aeneas.Std Result bald_output_apply_merge
namespace MergeLookupCases

-- Which foreign types there are, and whether they have parameters, depends on the rest of the workspace.
set_option linter.unusedTactic false in
/-- Nothing here reads a foreign type. -/
instance : Foreign Unit := by
  constructor
  all_goals intros
  all_goals exact Unit

/-- An error message has no content. The cases call nothing else that is foreign. -/
instance : Calls Unit := by
  constructor
  all_goals intros
  all_goals first | exact ok () | exact fail .panic

/-- Three fragments of 4, 60 and 8 bytes, whose copies are at 100, 200 and 40. -/
def frags : Slice bald_layout_merge_types.MergeFrag :=
  .from [⟨0#u32, 100#u32, 4#u32, true, 0#u8⟩, ⟨4#u32, 200#u32, 60#u32, true, 0#u8⟩, ⟨64#u32, 40#u32, 8#u32, false, 0#u8⟩] (by simp; scalar_tac)

def table : bald_layout_merge_types.PreparedFragments := .Table frags (.Wide (.from [0#u32, 2#u32] (by simp; scalar_tac)))

def empty : PreparedCache := ⟨table, Array.repeat 32#usize 0#u64, Array.repeat 32#usize 0#u64⟩

def ask : List Std.U64 → PreparedCache → List (Option Nat)
  | [], _ => []
  | x :: xs, c => match (PreparedCache.offset c x).match with
    | .ok (.Ok v, c') => some v.val :: ask xs c'
    | .ok (.Err _, c') => none :: ask xs c'
    | _ => []

/-- 5 and 37 share a slot of the memo. -/
def INIT15 : List (Option Nat) := ask [5#u64, 5#u64, 37#u64, 5#u64] empty

/-- The end of the last fragment has a place, and the byte after it has none. -/
def INIT15.last : List (Option Nat) := ask [3#u64, 72#u64, 73#u64] empty

end MergeLookupCases
