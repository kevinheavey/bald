import ParallelWrite

/-! Rank marked ordinals in two words, and refuse repeated or large ordinals. -/
open Aeneas Aeneas.Std Result
open bald_parallel_write
namespace OrdinalRankCases

def slice {T : Type} (w : List T) : Slice T := if h : w.length ≤ Usize.max then Slice.from w h else Slice.new _

/-- The word starts and the total for two blocks of one word. -/
def WordStarts : Option (List Nat × Nat) :=
  match (ordinal_starts 1#usize (slice [5#u64,1#u64,3#u64]) (slice [2#usize,1#usize,2#usize])).match with
  | .ok (s,t) => some (s.val.map (·.val),t.val)
  | _ => none

def RankBelow : Option Nat :=
  match (ordinal_rank (slice [5#u64,3#u64]) (slice [0#usize,2#usize]) 65#usize).match with
  | .ok r => some r.val
  | _ => none

def OrdinalBit : Option (Nat × Nat) :=
  match (ordinal_mark 97#usize).match with
  | .ok (w,b) => some (w.val,b.val)
  | _ => none

def check (count items total : Std.Usize) : Option Bool :=
  match (validate_ordinals (slice [5#u64]) count items total).match with
  | .ok (.Ok _) => some true
  | .ok (.Err _) => some false
  | _ => none

def CheckRepeat := check 2#usize 3#usize 3#usize
def CheckRange := (check 2#usize 2#usize 3#usize,check 2#usize 2#usize 2#usize)

end OrdinalRankCases
