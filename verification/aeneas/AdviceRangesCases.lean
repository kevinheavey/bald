import MemoryAdvice

/-! Observations on a few small ranges. -/
open Aeneas Aeneas.Std Result bald_memory_advice
namespace AdviceRangesCases

def spans (l : List (Nat × Nat)) (h : l.length ≤ 4 := by decide) : alloc.vec.Vec (Std.Usize × Std.Usize) :=
  .from (l.map fun r => (⟨BitVec.ofNat _ r.1⟩,⟨BitVec.ofNat _ r.2⟩))
    (by have := Std.Usize.max_def; simp; scalar_tac)

/-- The chunks for these ranges with pages of 16 bytes. -/
def advise (l : List (Nat × Nat)) (h : l.length ≤ 4 := by decide) : Option (List (Nat × Nat)) :=
  match (pages.input_discard_chunks (spans l h) 16#usize).match with
  | .ok v => some (v.val.map fun r => (r.1.val,r.2.val))
  | _ => none

def AdviceChunk : Option Nat :=
  match pages.discard_chunks.CHUNK.match with
  | .ok v => some v.val
  | _ => none
def AdviceTail := advise [(16,16)]
def AdviceTouch := advise [(0,16),(16,16)]
def AdviceNested := advise [(0,64),(16,16)]
def AdviceAligned := advise [(24,16)]
def AdviceRound := advise [(16,17)]
def AdviceOrder := advise [(32,1),(0,32)]

end AdviceRangesCases
