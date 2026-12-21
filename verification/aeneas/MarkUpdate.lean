import MarkWrite

/-! The observable effect of a late root is the union with one point.
This includes lookups past the last row and inside word padding. -/
open Aeneas Aeneas.Std
namespace Wasm.Marks

variable {ds : List Cell} {ws : List Std.U64} {p : Point} {d : Cell} {w : Std.U64}

theorem Target.duplicate (h : Target ds ws p d w) (old : live ds ws p = true) :
    changeBit ws d p.2 w = ws := by
  rw [h.read] at old
  have hit := h.current
  obtain ⟨inRange,atWord⟩ := List.getElem?_eq_some_iff.mp hit
  rw [changeBit,sameCell old,← atWord,List.set_getElem_self]

theorem Target.recount (h : Target ds ws p d w) :
    count (changeBit ws d p.2 w) = count ws + (!live ds ws p).toNat := by
  rw [h.read]
  exact recompute h.current p.2

theorem Target.update (h : Target ds ws p d w) (q : Point) :
    live ds (changeBit ws d p.2 w) q = (live ds ws q || decide (q = p)) := by
  have fit := (window h.inside).2.trans_le (h.shape.fits (List.mem_of_getElem? h.slot))
  by_cases same : q = p
  · subst q
    have on : (addBit w p.2).bv.getLsbD (p.2%64) = true :=
      (mark _ _ _ (by omega)).mpr (Or.inr rfl)
    simp [live,h.slot,test,h.inside,changeBit,fit,on]
  simp only [same,decide_false,Bool.or_false,live]
  cases atQ : ds[q.1]? with
  | none => rfl
  | some e =>
    by_cases inside : q.2 < width e
    · by_cases overlap : index d p.2 = index e q.2
      · have small : q.2/64 < span (width e) := by unfold span; omega
        obtain ⟨row,rfl⟩ := h.cover atQ small overlap
        have different : q.2%64 ≠ p.2%64 := by
          unfold index at overlap
          intro eq
          exact same (Prod.ext row.symm (by omega))
        have bitEq : (addBit w p.2).bv.getLsbD (q.2%64) = w.bv.getLsbD (q.2%64) := by
          apply Bool.eq_iff_iff.mpr
          rw [addBit,mark w.bv _ _ (by omega)]
          simp [different]
        simp only [test,changeBit,← overlap,List.getElem?_set_self fit,h.current,bitEq]
      · simp [test,changeBit,List.getElem?_set_ne overlap]
    · simp [test,inside]

theorem writable (shape : Shape ds ws) (ok : legal ds p) :
    ∃ d w, Target ds ws p d w := by
  obtain ⟨d,slot,inside⟩ := ok
  obtain ⟨w,atWord⟩ := shape.word (List.mem_of_getElem? slot) p.2 inside
  exact ⟨d,w,shape,slot,inside,atWord⟩

#print axioms Target.duplicate
#print axioms Target.recount
#print axioms Target.update
#print axioms writable
end Wasm.Marks
