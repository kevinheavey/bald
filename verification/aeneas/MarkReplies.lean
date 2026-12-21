import MarkHistory

/-! An insertion returns true exactly for the first request at an
initially dead function. This characterizes every reply, including
arbitrarily long runs of duplicates and interleaved object updates. -/
open Aeneas Aeneas.Std Result bitmap
namespace Wasm.Marks

theorem reply (seen : Point → Bool) (prior rest : List Point) (p : Point) :
    (flags seen (prior ++ p :: rest))[prior.length]? = some (!unionOf seen prior p) := by
  induction prior generalizing seen with
  | nil => simp [flags,unionOf]
  | cons a xs ih =>
    simp only [List.cons_append,flags,List.length_cons,List.getElem?_cons_succ]
    rw [ih,tailSet]

theorem idempotent (ds : Rows) (ws : Words) (n : Std.Usize) (p : Cell)
    (shape : Shape ds.val ws.val) (size : n.val = count ws.val)
    (enough : extent ds.val ≤ Usize.max) (safe : legal ds.val (point p))
    (on : live ds.val ws.val (point p) = true) :
    Reachable.insert (.Bits ds ws n) p = ok (false, .Bits ds ws n) := by
  obtain ⟨d,w,t⟩ := writable shape safe
  obtain ⟨mid,k,step,changed,exactCount⟩ := insert ds ws n p d w t size enough
  have e : mid = ws := alloc.vec.Vec.ext _ _ (changed.trans (t.duplicate on))
  subst mid
  rw [step,on,UScalar.eq_of_val_eq (exactCount.trans size.symm)]
  rfl

#print axioms reply
#print axioms idempotent
end Wasm.Marks
