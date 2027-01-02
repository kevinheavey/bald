import ComdatElection

open Aeneas Aeneas.Std Result bald_comdat_election
namespace GroupElectionCases

def GroupTag : Option Bool :=
  match (do
      let (_, a) ← encode 0#u64 1#u32 0#u8 1#u32
      let (_, b) ← encode 1#u64 1#u32 0#u8 2#u32
      action a b).match with
  | .ok .Next => some true
  | .ok _ => some false
  | _ => none

def GroupOrder : Option Bool :=
  match (do
      let (_, a) ← encode 8#u64 9#u32 4#u8 3#u32
      let (_, b) ← encode 8#u64 9#u32 4#u8 1#u32
      action a b).match with
  | .ok .Claim => some true
  | .ok _ => some false
  | _ => none

def GroupDisplaced : Option Nat :=
  match (do
      let (_, a) ← encode 8#u64 9#u32 4#u8 3#u32
      displaced a).match with
  | .ok index => some index.val
  | _ => none

end GroupElectionCases
