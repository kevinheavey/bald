import ElfReplaceSpans

/-! Small sets of ranges, with their exact answers. -/
open Aeneas Aeneas.Std Result bald_elf_replace_spans
open core.iter.traits.iterator
namespace SpanCases

abbrev Range := Std.U64 × Std.U64

def vec {T : Type} (l : List T) (fits : l.length ≤ 8 := by decide) : alloc.vec.Vec T :=
  .from l (by scalar_tac)

/-- The entries of a set of ranges, with inclusive ends. -/
def entries (rs : alloc.vec.Vec Range) : List (Nat × Nat) :=
  match (Spans.new (core.iter.traits.collect.IntoIteratorVec Range) rs).match with
  | .ok v => v.val.map fun x => (x.first.val,x.last.val)
  | _ => []

def SpanJoin := entries (vec [(1#u64,2#u64),(0#u64,1#u64),(4#u64,1#u64)])
def SpanCut := entries (vec [(7#u64,1#u64),(0#u64,2#u64)])
def SpanEmpty := entries (vec [(5#u64,0#u64),(9#u64,1#u64)])

def SpanSearch : Option Bool :=
  match (Spans.contains (vec [⟨1#u64,2#u64⟩,⟨7#u64,9#u64⟩]) 5#u64).match with
  | .ok b => some b
  | _ => none

/-- Whether one of the ranges holds the whole of another. -/
def held (rs : alloc.vec.Vec Range) (q : Range) : Option Bool :=
  match (do
    let v ← holding (core.iter.traits.iterator.IteratorVecIntoIter Range) rs
    holding_index.closure_2.Insts.CoreOpsFunctionFnPairU64U64Bool.call v q).match with
  | .ok b => some b
  | _ => none

def HoldEnd := held (vec [(4#u64,8#u64)]) (6#u64,6#u64)
def HoldLonger := held (vec [(4#u64,2#u64),(4#u64,8#u64)]) (6#u64,6#u64)

def SpanBound : Option Bool :=
  match (do
    let c ← before_end 3#u64 4#u64
    before_end.closure.Insts.CoreOpsFunctionFnTupleU64Bool.call c 7#u64).match with
  | .ok b => some b
  | _ => none

def SpanUnited : Option (Nat × Nat) :=
  match (Occupied.union ⟨1#u64,5#u64⟩ ⟨3#u64,9#u64⟩).match with
  | .ok u => some (u.first.val,u.last.val)
  | _ => none

/-- A step of the owner sweep after owner 1 has occupied bytes up to 9. -/
def step (first last : Std.U64) (owner : Std.Usize) : Option (Bool × Option (Nat × Nat)) :=
  match (owner_conflict (some (1#usize,9#u64)) first last owner).match with
  | .ok (hit,active) => some (hit,active.map fun x => (x.1.val,x.2.val))
  | _ => none

def SpanOwner := step 9#u64 12#u64 2#usize
def SpanReach := step 4#u64 6#u64 1#usize

end SpanCases
