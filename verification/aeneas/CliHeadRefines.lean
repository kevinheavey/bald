import CliHead
import CliWordsRefines

/-! Parser scheduling. These are the sources of the next head at the
top of parse_options. An operand read goes directly to the word cursor. -/
open Aeneas Aeneas.Std Result bald_args_parser alloc.vec bald_args_spelling
open core.iter.traits.iterator IteratorStream CliWords.Extracted

namespace CliHead.Extracted

abbrev Head (T : Type) := Option T × Str
abbrev Pending (T I : Type) := Option (Head T) × Vec (Head T) × I
variable {T I : Type} (it : Iterator I Str)

def take (p : Pending T I) := next_option it p.1 p.2.1 p.2.2

theorem retry (h : Head T) (shorts : Vec (Head T)) (i : I) :
    next_option it (some h) shorts i = ok (some h, none, shorts, i) := rfl

theorem short (h : Head T) (below shorts : Vec (Head T)) (i : I)
    (top : shorts.val = below.val ++ [h]) :
    next_option it none shorts i = ok (some h, none, below, i) := by
  simp [next_option, Vec.pop_last below h shorts top]

theorem fresh (shorts : Vec (Head T)) (i j : I) (w : Option Str)
    (empty : shorts.val = []) (step : it.next i = ok (w, j)) :
    next_option it none shorts i = ok (w.map (none, ·), none, shorts, j) := by
  cases w <;> simp [next_option, Vec.pop_empty shorts empty, step,
    core.option.Try.branch, core.option.FromResidual.from_residual]

private theorem plain (shorts : Vec (Head T)) (i : I) (ws : List Str)
    (empty : shorts.val = []) (input : Reads it.next i ws) :
    Reads (take it) (none, shorts, i) (ws.map (none, ·)) := by
  induction input with
  | nil stop => exact .nil (fresh it shorts _ _ _ empty stop)
  | cons step _ ih => exact .cons (fresh it shorts _ _ _ empty step) ih

private theorem expand (shorts : Vec (Head T)) (i : I) (ws : List Str)
    (input : Reads it.next i ws) :
    Reads (take it) (none, shorts, i) (shorts.val.reverse ++ ws.map (none, ·)) := by
  generalize rev : shorts.val.reverse = hs
  induction hs generalizing shorts with
  | nil => exact plain it shorts i ws (by simpa using rev) input
  | cons h hs ih =>
    have top : shorts.val = hs.reverse ++ [h] := by
      simpa using congrArg List.reverse rev
    have size := shorts.property
    rw [top, List.length_append] at size
    let below : Vec (Head T) := .from hs.reverse (by omega)
    exact .cons (short it h below shorts i (by simpa [below] using top)) (ih below (by simp [below]))

/-- Drain all currently queued work, preserving source words. Handlers
may change the queue between calls. The three step laws apply again
to that new state without assumptions on how it was constructed. -/
theorem order (r : Option (Head T)) (shorts : Vec (Head T)) (c : ArgumentCursor I)
    (ws : List Str) (input : Reads it.next c.rest ws) :
    Reads (take (cursor it)) (r, shorts, c)
      (r.toList ++ shorts.val.reverse ++ (c.value.toList ++ ws).map (none, ·)) := by
  have after := expand (cursor it) shorts c _ (contents it c ws input)
  cases r with
  | none => exact after
  | some h => exact .cons (retry _ h shorts c) after

theorem argv (r : Option (Head T)) (shorts : Vec (Head T))
    (args : Slice Str) (lld : Bool) (queued : Option Str) :
    Reads (take (cursor (IteratorSliceIter Str))) (r, shorts, ⟨⟨args, 0⟩, queued, lld⟩)
      (r.toList ++ shorts.val.reverse ++ (queued.toList ++ args.val).map (none, ·)) :=
  order _ _ _ _ _ (IteratorStream.slice args)

end CliHead.Extracted
