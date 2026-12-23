import ElfReplaceSpans

/-! One or two taken ranges and a question. -/
open Aeneas Aeneas.Std Result bald_elf_replace_spans
namespace TakenSpansCases

private def fresh : Taken := ⟨alloc.vec.Vec.new _,⟨[],false⟩,0#u64,⟨[],false⟩⟩

private def taken : List (Std.U64 × Std.U64) → Result Taken := fun l => l.foldlM Taken.push fresh

/-- The second range ends where the first starts, so they share one address. -/
def TakenJoin : List (Nat × Nat) :=
  match (taken [(4#u64,5#u64),(0#u64,5#u64)]).match with
  | .ok t => t.spans.entries.map fun e => (e.1.val,e.2.val)
  | _ => []

private def asks (l : List (Std.U64 × Std.U64)) (start size : Std.U64) : Option Bool :=
  match (do Taken.meets (← taken l) start size).match with
  | .ok b => some b
  | _ => none

/-- An empty range where the question ends, and a range above a later one. -/
def TakenPoint := asks [(8#u64,0#u64)] 5#u64 3#u64
def TakenTop := asks [(10#u64,5#u64),(0#u64,5#u64)] 12#u64 1#u64

/-- Two ranges of the same one byte. -/
def OverlapEnd : Option Bool :=
  match (ranges_overlap (5#u64,1#u64) (5#u64,1#u64)).match with
  | .ok b => some b
  | _ => none

end TakenSpansCases
