import OutputPrepareRanges

/-! Observations on the callback, which accepts one range only, and on the ranges kept. -/
open Aeneas Aeneas.Std Result bald_output_prepare_ranges
namespace RangeCutsCases

abbrev Range := Std.U64 × Std.U64

/-- A callback that fails on any other range. -/
def sole : core.ops.function.FnMut Range Range Unit where
  FnOnceInst := { call_once := fun e r => if e = r then ok () else fail .panic }
  call_mut e r := if e = r then ok ((), e) else fail .panic

def accepted (r : Result Unit) : Bool :=
  match r.match with
  | .ok _ => true
  | _ => false

theorem room (l : List Range) (h : l.length ≤ 2) : l.length ≤ Std.Usize.max := by scalar_tac

/-- The gap 5..10 with an owner of 5..8. -/
def GapEmpty : Bool := accepted (nested.NestedRanges.uncovered sole (.from [(5#u64, 8#u64)] (room _ (by decide))) 5#u64 10#u64 (8#u64, 10#u64))

/-- The gap 5..10 with an owner of 7..10. -/
def GapTail : Bool := accepted (nested.NestedRanges.uncovered sole (.from [(7#u64, 10#u64)] (room _ (by decide))) 5#u64 10#u64 (5#u64, 7#u64))

def clears (covered : List Range) (h : covered.length ≤ 2) (expected : Range) : Bool :=
  accepted (clear.subtract_sorted (core.iter.traits.collect.IntoIterator.Blanket (core.iter.traits.iterator.IteratorSliceIter Range)) sole
    ⟨.from [(0#u64, 12#u64)] (room _ (by decide)), 0⟩ (.from covered (room _ h)) expected)

/-- One owner encloses another. -/
def ClearNested : Bool := clears [(0#u64, 10#u64), (2#u64, 4#u64)] (by decide) (10#u64, 12#u64)

def ClearEmpty : Bool := clears [(0#u64, 10#u64)] (by decide) (10#u64, 12#u64)

/-- What `new` keeps of two ranges, as numbers. -/
def kept (p q : Range) (expected : Option (List (Nat × Nat))) : Bool :=
  match (nested.NestedRanges.new (.from [p,q] (room _ (by simp)))).match with
  | .ok r => (r.map fun r => r.val.map fun r => (r.1.val,r.2.val)) == expected
  | _ => false

/-- A range within the one before it. -/
def NestedEnclosed : Bool := kept (0#u64, 10#u64) (2#u64, 4#u64) (some [(0,10)])

/-- Ranges which touch. -/
def NestedAdjacent : Bool := kept (0#u64, 5#u64) (5#u64, 10#u64) (some [(0,10)])

/-- An empty range is not reversed. -/
def NestedReversed : Bool := kept (0#u64, 5#u64) (7#u64, 7#u64) (some [(0,5),(7,7)])

end RangeCutsCases
