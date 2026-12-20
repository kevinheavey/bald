import WasmCommon

/-! Each step performs the section check, then the alignment, then
the cursor check. In particular an oversized section cannot alter
either the address slot or the cursor. -/
open Aeneas Aeneas.Std Result ControlFlow memory memory.bald_wasm_select.select
open Aeneas.Std.core.result.Result.Insts
namespace Wasm.Room

abbrev Iter := core.slice.iter.IterMut Slot
abbrev Back := Iter → Iter
abbrev Replace := Iter → Option Slot → Iter

def effect (it : Iter) (update : Replace) (back : Back) (size : Std.U64)
    (r : Status) (pos address : Std.U64) :
    ControlFlow (Iter × Back × Std.U64) (Status × Std.U64 × Iter) :=
  let write := fun t => back (update t (some (address,size)))
  match r with
  | .Ok _ => .cont (it,write,pos)
  | .Err e => .done (.Err e,pos,write it)

set_option maxHeartbeats 800000 in
theorem cell (it it' : Iter) (back : Back) (update : Replace) (start p n : Std.U64)
    (read : core.slice.iter.IteratorIterMut.next it = ok (some (p,n),it',update)) :
    ∃ (r : Status) (pos address : Std.U64),
      allocate start.val p.val n.val = (r,pos.val,address.val) ∧
      place_allocations_loop.body it back start = ok (effect it' update back n r pos address) := by
  have cast : UScalar.cast .U32 p = width p := rfl
  have maxVal : (core.convert.num.FromU64U32.from core.num.U32.MAX).val = 2^32-1 := by rw [core.convert.num.FromU64U32.from_val_eq]; rfl
  simp only [place_allocations_loop.body,read,uncurry,bind_ok,lift,cast]
  by_cases large : n > core.convert.num.FromU64U32.from core.num.U32.MAX
  · have limit : 2^32 ≤ n.val := by scalar_tac
    refine ⟨tooLarge,start,p,?_,?_⟩
    · simp only [allocate,limit,ite_true]
    · simp only [large,ite_true,effect,tooLarge]
  have limit : ¬2^32 ≤ n.val := by scalar_tac
  simp only [allocate,ite_eq_right limit,ite_eq_right large,← narrowPower]
  by_cases bad : 64 ≤ (width p).val
  · refine ⟨badPower,start,p,?_,?_⟩
    · simp only [bad,ite_true]
    · simp only [noAlignment start _ bad,bind_ok,CoreOpsTry.branch,propagate,effect,badPower]
  simp only [ite_eq_right bad]
  rcases alignPower start _ (by exact lt_of_not_ge bad) with ⟨run,over⟩ | ⟨base,run,eq⟩
  · refine ⟨noRoom,start,p,?_,?_⟩
    · simp only [over,ite_true]
    · simp only [run,bind_ok,CoreOpsTry.branch,propagate,effect,noRoom]
  have room := not_le.mpr (bounded base)
  simp only [← eq,ite_eq_right room,run,bind_ok,CoreOpsTry.branch,core.option.Option.ok_or]
  rcases sum base n with ⟨h,over⟩ | ⟨pos,h,finish⟩
  · refine ⟨endTooHigh,start,base,?_,?_⟩
    · simp only [over,ite_true]
    · simp only [h,bind_ok,propagate,effect,endTooHigh]
  · refine ⟨.Ok (),pos,base,?_,?_⟩
    · simp only [← finish,ite_eq_right (not_le.mpr (bounded pos))]
    · simp only [h,bind_ok,effect]

#print axioms cell
end Wasm.Room
