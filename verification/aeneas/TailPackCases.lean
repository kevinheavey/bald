import CoffTailMerge

/-! Observations on fixed names. A changed operation must change one. -/
open Aeneas Aeneas.Std Result bald_coff_tail_merge
namespace TailPackCases

def text (l : List Nat) (h : l.length ≤ Std.Usize.max) : Slice Std.U8 :=
  .from (l.map fun n => ⟨BitVec.ofNat 8 n⟩) (by simpa using h)

theorem small {n : Nat} (h : n ≤ 64) : n ≤ Std.Usize.max := by
  have := Std.Usize.max_def; scalar_tac

/-- Two names which differ in the ninth byte from the end. -/
def left : Slice Std.U8 := text [1, 9, 2, 3, 4, 5, 6, 7, 8, 9] (small (by decide))
def right : Slice Std.U8 := text [2, 8, 2, 3, 4, 5, 6, 7, 8, 9] (small (by decide))
def brief : Slice Std.U8 := text [8, 9] (small (by decide))

def order (r : Result Ordering) : Option Int :=
  match r.match with
  | .ok .lt => some (-1)
  | .ok .eq => some 0
  | .ok .gt => some 1
  | _ => none

def TailRest := order (reversed_cmp left right)
def TailFill := order (reversed_cmp brief (text [1, 2, 3] (small (by decide))))
def TailLength := order (reversed_cmp brief (text [0, 8, 9] (small (by decide))))

def key (r : Result (Std.U64 × Std.U32 × Std.U32 × Std.U32)) : Option (Nat × Nat × Nat × Nat) :=
  match r.match with
  | .ok (w, a, l, i) => some (w.val, a.val, l.val, i.val)
  | _ => none

def TailKey := key (name_key left 3#usize 5#usize)

/-- Two entries with one word, the names `left` and `right` side by side. -/
def TailTurn := order (compare (text [1, 9, 2, 3, 4, 5, 6, 7, 8, 9, 2, 8, 2, 3, 4, 5, 6, 7, 8, 9] (small (by decide)))
  (2#u64, 0#u32, 10#u32, 0#u32) (2#u64, 10#u32, 10#u32, 1#u32))

def packed (r : Result (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U32)) : Option (List Nat × List Nat) :=
  match r.match with
  | .ok (s, o) => some (s.val.map (·.val), o.val.map (·.val))
  | _ => none

/-- `left`, its last three bytes, and its first two. -/
def names : alloc.vec.Vec (Std.U64 × Std.U32 × Std.U32 × Std.U32) :=
  .from [(0#u64, 0#u32, 10#u32, 2#u32), (0#u64, 7#u32, 3#u32, 0#u32), (0#u64, 0#u32, 2#u32, 1#u32)] (small (by decide))

def TailOffset := packed (pack left names)
def TailNul := packed (pack left names)

end TailPackCases
