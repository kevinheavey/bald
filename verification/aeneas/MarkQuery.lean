import Bitmap
import MarkAddress

/-! `contains` rejects missing rows and out-of-range columns without
reading a word, even when the row starts at the end of the vector. -/
open Aeneas Aeneas.Std Result bitmap alloc.vec
namespace Wasm.Marks

abbrev probe := Reachable.contains.closure.Insts.CoreOpsFunctionFnOnceTupleShared2PairUsizeUsizeBool

theorem inspect (ws : Words) (d : Cell) (c : Std.Usize) (fits : stop d ≤ ws.val.length) :
    probe.call_once (c,ws) d = ok (test ws.val d c.val) := by
  by_cases inside : c.val < width d
  · obtain ⟨q,j,r,div,add,jv,rem,rv⟩ := locate ws d c fits inside
    have valid : j.val < ws.val.length := by rw [jv]; exact (window inside).2.trans_le fits
    let w := ws.val[j.val]
    have hit : ws.val[j.val]? = some w := List.getElem?_eq_getElem valid
    have selected := read ws j hit
    have small : r.val < 64 := by omega
    have runs := left r small
    have bit := checkBit w r.val small
    rw [rv] at bit
    have lt : c < d.2 := inside
    have atWord : ws.val[index d c.val]? = some w := jv ▸ hit
    cases d
    simp only [Reachable.contains.closure.Insts.CoreOpsFunctionFnOnceTupleShared2PairUsizeUsizeBool.call_once,uncurry,
      lt,↓reduceIte,div,bind_ok,OverflowMode.addSize add,selected,rem,runs,lift,bit,rv,
      test,inside,decide_true,Bool.true_and,atWord]
  · have outside : ¬ c < d.2 := inside
    cases d
    simp only [Reachable.contains.closure.Insts.CoreOpsFunctionFnOnceTupleShared2PairUsizeUsizeBool.call_once,uncurry,
      outside,↓reduceIte,test,inside,decide_false,Bool.false_and]

theorem query (ds : Rows) (ws : Words) (n : Std.Usize) (p : Cell)
    (shape : Shape ds.val ws.val) :
    Reachable.contains (.Bits ds ws n) p = ok (live ds.val ws.val (point p)) := by
  obtain ⟨i,c⟩ := p
  simp only [Reachable.contains,core.slice.Slice.get,Vec.deref,uncurry,bind_ok,point,live]
  cases found : ds.val[i.val]? with
  | none => simp [found,core.option.Option.is_some_and]
  | some d =>
    simpa [found,core.option.Option.is_some_and] using inspect ws d c (shape.fits (List.mem_of_getElem? found))

#print axioms inspect
#print axioms query
end Wasm.Marks
