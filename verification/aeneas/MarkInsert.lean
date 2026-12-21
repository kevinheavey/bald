import Bitmap
import MarkAddress
import MarkUpdate

/-! Read and write through the actual mutable index. Re-inserting a
live bit writes back the unchanged word and preserves the count. -/
open Aeneas Aeneas.Std Result alloc.vec bitmap
namespace Wasm.Marks

theorem insert (ds : Rows) (ws : Words) (n : Std.Usize) (p d : Cell) (w : Std.U64)
    (h : Target ds.val ws.val (point p) d w) (size : n.val = count ws.val)
    (enough : extent ds.val ≤ Usize.max) :
    ∃ xs m, Reachable.insert (.Bits ds ws n) p =
        ok (!live ds.val ws.val (point p),.Bits ds xs m) ∧
      xs.val = changeBit ws.val d p.2.val w ∧ m.val = count xs.val := by
  have fits := h.shape.fits (List.mem_of_getElem? h.slot)
  obtain ⟨q,j,r,div,add,jv,rem,rv⟩ := locate ws d p.2 fits h.inside
  have hit : ws.val[j.val]? = some w := by rw [jv]; exact h.current
  have slot : ds.val[p.1.val]? = some d := h.slot
  have valid : p.2 < d.2 := h.inside
  have seen : live ds.val ws.val (point p) = w.bv.getLsbD (p.2.val%64) := h.read
  have small : r.val < 64 := by omega
  have mask := left r small
  have clear := checkBit w r.val small
  have selected := read ds p.1 slot
  have update := modify ws j hit
  have stay := unchanged ws j hit
  have next := h.recount
  have limit := (room h.preserves).trans enough
  rw [next,seen] at limit
  rw [seen] at next
  have store : (ws.set j (w ||| asWord (single r.val))).val =
      changeBit ws.val d p.2.val w := by
    rw [Vec.set_val_eq,jv,rv]
    rfl
  rw [rv] at clear store
  dsimp only [point] at next
  cases p
  cases d
  simp only [Reachable.insert,uncurry,selected,bind_ok,massert,valid,↓reduceIte,div,
    OverflowMode.addSize add,update,rem,mask,lift,clear,rv,seen]
  cases on : w.bv.getLsbD (_%64) with
  | true =>
    simp only [Bool.not_true,↓reduceIte,stay]
    have prior := h.duplicate (seen.trans on)
    exact ⟨ws,n,rfl,prior.symm,size⟩
  | false =>
    simp only [on,Bool.not_false,Bool.toNat_true] at limit next
    obtain ⟨m,inc,mv⟩ := returned (Std.Usize.add_spec (x := n) (y := 1#usize) (by simp; omega))
    refine ⟨_,m,?_,store,?_⟩
    · simp [OverflowMode.addSize inc]
    · rw [store,next]
      simpa [size] using mv

#print axioms insert
end Wasm.Marks
