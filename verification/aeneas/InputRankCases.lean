import InputRank

/-! Ranks of two ungrouped inputs and of a script's entries, and the next free rank after one input. -/
open Aeneas Aeneas.Std Result bald_input_rank
namespace InputRankCases

private instance : Foreign Unit := ⟨Unit⟩

def input (group : Std.U32) : bald_args_common.Input :=
  ⟨.Lib "",true,false,false,false,false,false,false,false,false,group⟩

def LAY7 : Option Nat :=
  match (Renumber.place ⟨0#u32,0#u32,none⟩ 1024#u32 0#u32).match with
  | .ok (_,state) => some state.next.val
  | _ => none

def OPT6 : Option (List Nat) :=
  match (scan_ranks (Array.make 2#usize [input 0#u32,input 0#u32]).to_slice 0#u32).match with
  | .ok ranks => some (ranks.val.map (·.val))
  | _ => none

/-- The ranks of a script's entries with these GROUP numbers. -/
def entries (s : EntryRanks) (last : Std.U32) : List Std.U32 → Option (List Nat)
  | [] => some []
  | g::gs => match (s.next g last).match with
    | .ok (some r,s,last) => (entries s last gs).map (r.val :: ·)
    | _ => none

def EntryGroup : Option (List Nat) := entries ⟨none,0#u32⟩ 1024#u32 [1#u32,1#u32,0#u32,0#u32,2#u32]
def EntryOuter : Option (List Nat) := entries ⟨some 7#u32,0#u32⟩ 1024#u32 [1#u32,0#u32]

end InputRankCases
