import OverflowMode
import Memory
import WasmArithmetic

/-! Compare stack placement with unbounded arithmetic. Alignment can
overflow before we even inspect the requested stack size. -/
open Aeneas Aeneas.Std Result memory memory.bald_wasm_select.select
open Aeneas.Std.core.result.Result.Insts
open OverflowMode
namespace Wasm.Room

theorem bounded (x : Std.U64) : x.val < 2^64 := x.bv.isLt

theorem propagate (α : Type) (e : Str) :
    CoreOpsTry_traitFromResidualResult.from_residual α (core.convert.FromSame Str) (.Err e) =
      ok (.Err e) :=
  bind_ok e (fun v => ok (core.result.Result.Err v : core.result.Result α Str))

theorem alignedAt (x : Std.U64) :
    (checked_align x 4#u32 = ok (.Err (toStr "linear memory overflow")) ∧
      2^64 ≤ aligned x.val 4) ∨
    ∃ z, checked_align x 4#u32 = ok (.Ok z) ∧ z.val = aligned x.val 4 := by
  obtain ⟨mask,sub,branches⟩ := alignment x 16#u64 4 rfl (by decide)
  simp only [checked_align,sixteen,lift,bind_ok,core.option.Option.ok_or,CoreOpsTry.branch,
    bald_arithmetic.checked_align_up_pow2,bald_arithmetic.Pow2Alignment.new,
    power 16#u64 4 rfl,ite_true,bald_arithmetic.Pow2Alignment.checked_align_up,sub64 sub]
  rcases branches with ⟨h,b⟩ | ⟨s,h,eq⟩
  · exact .inl ⟨by simp only [h,bind_ok],b⟩
  · refine .inr ⟨_,?_,eq⟩
    simp only [h,bind_ok,bald_arithmetic.Pow2Alignment.align_down,sub64 sub,lift]

def origin (dataEnd : Std.U64) (first pic : Bool) : Nat :=
  if first || pic then 0 else aligned dataEnd.val 4

def Placed (bottom size : Nat) (r : core.result.Result Stack Str) : Prop :=
  if 2^64 ≤ bottom then r = .Err (toStr "linear memory overflow")
  else if size % 16 ≠ 0 then r = .Err (toStr "stack size must be 16-byte aligned")
  else if 2^64 ≤ bottom + size then r = .Err (toStr "stack size overflow")
  else ∃ s, r = .Ok s ∧ s.bottom.val = bottom ∧ s.top.val = bottom + size ∧
      s.top.val - s.bottom.val = size

private def finishStack (bottom size : Std.U64) : Result (core.result.Result Stack Str) := do
  let b ← core.num.U64.is_multiple_of size 16#u64
  if b then
    let o ← lift (Std.U64.checked_add bottom size)
    let r ← core.option.Option.ok_or o (toStr "stack size overflow")
    let cf ← CoreOpsTry.branch r
    match cf with
    | .Continue val => ok (.Ok { bottom, top := val })
    | .Break residual =>
      CoreOpsTry_traitFromResidualResult.from_residual Stack (core.convert.FromSame Str) residual
  else ok (.Err (toStr "stack size must be 16-byte aligned"))

private theorem finish (bottom size : Std.U64) :
    finishStack bottom size ⦃ r => Placed bottom.val size.val r ⦄ := by
  simp only [finishStack,multiple,bind_ok,decide_eq_true_eq,Placed,ite_eq_right (not_le.mpr (bounded bottom))]
  by_cases good : size.val % 16 = 0
  · simp only [good,ite_true,ne_eq,not_true_eq_false,ite_false]
    rcases sum bottom size with ⟨h,over⟩ | ⟨z,h,eq⟩
    · simp only [h,lift,bind_ok,core.option.Option.ok_or,CoreOpsTry.branch,
        propagate,WP.spec_ok,ite_eq_left over]
    · have lt := bounded z
      have valid : ¬ 2^64 ≤ bottom.val + size.val := by omega
      simp only [h,lift,bind_ok,core.option.Option.ok_or,CoreOpsTry.branch,WP.spec_ok,ite_eq_right valid]
      exact ⟨_,rfl,rfl,eq,by simp [eq]⟩
  · simp only [ite_eq_right good,ite_eq_left good,WP.spec_ok]

theorem stack (dataEnd size : Std.U64) (first pic : Bool) :
    Stack.place dataEnd size first pic ⦃ r => Placed (origin dataEnd first pic) size.val r ⦄ := by
  cases first
  · cases pic
    · rcases alignedAt dataEnd with ⟨h,over⟩ | ⟨z,h,eq⟩
      · simp only [Stack.place, Bool.false_eq_true, ite_false, h, bind_ok,CoreOpsTry.branch]
        simp only [propagate,WP.spec_ok,origin,Bool.false_or,Bool.false_eq_true,
          ite_false,Placed,ite_eq_left over]
      · simp only [Stack.place, Bool.false_eq_true, ite_false, h, bind_ok,CoreOpsTry.branch]
        have good := finish z size
        rw [eq] at good
        exact good
    · exact finish 0#u64 size
  · exact finish 0#u64 size

#print axioms alignedAt
#print axioms stack
end Wasm.Room
