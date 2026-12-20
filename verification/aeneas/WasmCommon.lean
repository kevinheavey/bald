import OverflowMode
import WasmHeap

/-! Common symbol declarations combine two independent maxima. Before
placement the first field is a power, afterwards it is an address. -/
open Aeneas Aeneas.Std Result memory memory.bald_wasm_select.select
open Aeneas.Std.core.result.Result.Insts
open OverflowMode
namespace Wasm.Room

abbrev Slot := Std.U64 × Std.U64
abbrev Count := Nat × Nat
abbrev Status := core.result.Result Unit Str

def quantities (s : Slot) : Count := (s.1.val,s.2.val)
def width (p : Std.U64) : Std.U32 := UScalar.cast .U32 p

theorem narrowPower (p : Std.U64) : (width p).val = p.val % 2^32 := by
  simp [width,UScalar.cast_val_eq]

theorem includeMaxima (a x : Std.U64) (b : Std.U32) (y : Std.U64) :
    Allocation.include (a,x) b y ⦃ r =>
      quantities r.1 = (max a.val b.val,max x.val y.val) ∧ ∀ slot, r.2 slot = slot ⦄ := by
  simp [Allocation.include,lift,quantities]

theorem alignPower (start : Std.U64) (p : Std.U32) (small : p.val < 64) :
    (checked_align start p = ok (.Err (toStr "linear memory overflow")) ∧
      2^64 ≤ aligned start.val p.val) ∨
    ∃ z, checked_align start p = ok (.Ok z) ∧ z.val = aligned start.val p.val := by
  rcases shifted p with ⟨_,over⟩ | ⟨d,h,size,_⟩
  · omega
  obtain ⟨mask,sub,branches⟩ := alignment start d p.val size small
  simp only [checked_align,h,lift,bind_ok,core.option.Option.ok_or,CoreOpsTry.branch,
    bald_arithmetic.checked_align_up_pow2,bald_arithmetic.Pow2Alignment.new,
    power d p.val size,ite_true,bald_arithmetic.Pow2Alignment.checked_align_up,sub64 sub]
  rcases branches with ⟨e,b⟩ | ⟨s,e,eq⟩
  · exact .inl ⟨by simp only [e,bind_ok],b⟩
  · refine .inr ⟨_,?_,eq⟩
    simp only [e,bind_ok,bald_arithmetic.Pow2Alignment.align_down,sub64 sub,lift]

theorem noAlignment (start : Std.U64) (p : Std.U32) (bad : 64 ≤ p.val) :
    checked_align start p = ok (.Err (toStr "alignment overflow")) := by
  rcases shifted p with ⟨h,_⟩ | ⟨d,h,size,lt⟩
  · simp only [checked_align,h,lift,bind_ok,core.option.Option.ok_or,CoreOpsTry.branch,propagate]
  · omega

def tooLarge : Status := .Err (toStr "common data exceeds section size limit")
def badPower : Status := .Err (toStr "alignment overflow")
def noRoom : Status := .Err (toStr "linear memory overflow")
def endTooHigh : Status := .Err (toStr "common allocation overflow")

/-- Return the diagnostic, the new cursor and the new slot value.
The slot assignment precedes the checked cursor addition in Rust. -/
def allocate (start power size : Nat) : Status × Nat × Nat :=
  let p := power % 2^32
  let base := aligned start p
  if 2^32 ≤ size then (tooLarge,start,power)
  else if 64 ≤ p then (badPower,start,power)
  else if 2^64 ≤ base then (noRoom,start,power)
  else if 2^64 ≤ base + size then (endTooHigh,start,base)
  else (.Ok (),base + size,base)

#print axioms includeMaxima
#print axioms alignPower
end Wasm.Room
