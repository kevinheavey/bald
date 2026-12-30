import FilePlaces
import FilePlaceCases

/-! `.comment` and a table of debug information behind a loaded part of 0x1003 bytes. -/
open Aeneas Aeneas.Std Result bald_layout_unloaded FilePlaces
namespace FilePlaceExample

def data := FilePlaceCases.section 3#u64 0x10#u64 8#u64 0x1000#u64 false
def comment := FilePlaceCases.section 0x30#u64 6#u64 1#u64 0#u64 false
def debug := FilePlaceCases.section 0#u64 16#u64 8#u64 0#u64 false
def outs : Slice Section := .from [data,comment,debug] (by simp; scalar_tac)
def order : Slice Id := .from [0#u32,1#u32,2#u32] (by simp; scalar_tac)

theorem outs_ : outs.val = [data,comment,debug] := Slice.from_val _ _
theorem order_ : order.val = [0#u32,1#u32,2#u32] := Slice.from_val _ _

theorem ordered : Order outs order where
  once := by rw [order_]; decide +kernel
  valid := by rw [order_,outs_]; decide +kernel

/-- **`place` returns**, and the sections are placed if it finds room. -/
theorem behind : ∃ r outs' off, place outs order 0x1003#u64 = ok (r,outs',off) ∧ (r = .Ok () → Placed outs outs' order 0x1003 off.val) := by
  refine placed ordered 0x1003#u64 fun k s at_ past => ?_
  exfalso
  obtain ⟨id,here,there⟩ := at_
  have mem := List.mem_of_getElem? there
  rw [outs_] at mem
  have all_ : ∀ s ∈ [data,comment,debug],¬0x1003 < pos s := by decide +kernel
  exact all_ s mem past.1

#print axioms behind
end FilePlaceExample
