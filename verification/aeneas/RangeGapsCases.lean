import MachoIncrRanges

/-! Observations on the merged ranges, their gaps and both membership tests. -/
open Aeneas Aeneas.Std Result bald_macho_incr_ranges
namespace RangeGapsCases

abbrev Range := Std.U64 × Std.U64

theorem room (l : List Range) (h : l.length ≤ 2) : l.length ≤ Std.Usize.max := by scalar_tac

def yields {T : Type} [BEq T] (r : Result T) (expected : T) : Bool :=
  match r.match with
  | .ok x => x == expected
  | _ => false

def two (p q : Range) : Slice Range := .from [p,q] (room _ (by simp))

/-- The merged ranges, as numbers. -/
def merged (p q : Range) (expected : List (Nat × Nat)) : Bool :=
  yields (do let r ← Ranges.new (two p q); ok (r.val.map fun r => (r.1.val,r.2.val))) expected

/-- A range within the one before it. -/
def MergeNested : Bool := merged (0#u64,10#u64) (2#u64,4#u64) [(0,10)]

/-- Ranges which touch. -/
def MergeAdjacent : Bool := merged (0#u64,5#u64) (5#u64,10#u64) [(0,10)]

def MergeEmpty : Bool := merged (0#u64,5#u64) (7#u64,7#u64) [(0,5)]

/-- The end of a range is outside it. -/
def ContainsEnd : Bool :=
  yields (do let r ← Ranges.new (two (0#u64,5#u64) (7#u64,9#u64)); r.contains 5#u64) false

/-- The first two gaps in `from..to`. -/
def gaps (p q : Range) («from» «to» : Std.U64) (expected : List (Nat × Nat)) : Bool :=
  yields (do
    let r ← Ranges.new (two p q)
    let it ← r.gaps «from» «to»
    let next := (core.iter.traits.iterator.IteratorFilterMap
      (core.iter.traits.iterator.IteratorChain
        (core.iter.traits.iterator.IteratorTakeWhile
          (core.iter.traits.iterator.IteratorCopied (core.iter.traits.iterator.IteratorSliceIter Range) (BuiltinCopy Range))
          Ranges.gaps.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1PairU64U64Bool)
        (core.iter.traits.iterator.IteratorOnce Range))
      Ranges.gaps.closure_2.Insts.CoreOpsFunctionFnMutTuplePairU64U64OptionPairU64U64).next
    let (a,it) ← next it
    let (b,_) ← next it
    ok ((a.toList ++ b.toList).map fun r => (r.1.val,r.2.val))) expected

/-- The gap 5..7 between 0..5 and 7..9. -/
def GapsEmpty : Bool := gaps (0#u64,5#u64) (7#u64,9#u64) 5#u64 9#u64 [(5,7)]

def GapsTail : Bool := gaps (0#u64,5#u64) (7#u64,9#u64) 8#u64 12#u64 [(9,12)]

def asked (address : Std.U64) (expected : Bool) : Bool :=
  yields (do
    let r ← Ranges.new (two (0#u64,5#u64) (7#u64,9#u64))
    let c ← r.ascending
    let (answer,_) ← Ranges.ascending.closure.Insts.CoreOpsFunctionFnMutTupleU64Bool.call_mut c address
    ok answer) expected

def AscendingEnd : Bool := asked 5#u64 false

end RangeGapsCases
