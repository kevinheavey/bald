import WasmPlace

/-! A heap symbol requests alignment on demand. The callback for a
definition is needed only when the symbol is not already referenced. -/
open Aeneas Aeneas.Std Result memory memory.bald_wasm_select.select
open Aeneas.Std.core.result.Result.Insts
namespace Wasm.Room

theorem maximum (x y : Std.U64) : (core.cmp.impls.OrdU64.max x y).val = max x.val y.val := by
  unfold core.cmp.impls.OrdU64.max
  split <;> scalar_tac

def target (top reserved : Nat) (symbol : Bool) : Nat :=
  if symbol then aligned (max top reserved) 4 else max top reserved

def Heap (top reserved : Nat) (symbol : Bool) (limit : Nat)
    (r : core.result.Result Std.U64 Str) : Prop :=
  let need := target top reserved symbol
  if need ≤ limit then
    ∃ base, r = .Ok base ∧ base.val = need ∧ top ≤ base.val ∧ reserved ≤ base.val ∧ base.val ≤ limit
  else r = .Err (toStr "linear memory overflow")

private theorem checkEnd (top reserved : Nat) (symbol : Bool) (x limit : Std.U64)
    (exactEnd : x.val = target top reserved symbol) :
    (if x > limit then ok (.Err (toStr "linear memory overflow")) else ok (.Ok x))
      ⦃ r => Heap top reserved symbol limit.val r ⦄ := by
  have reaches : max top reserved ≤ x.val := by
    rw [exactEnd,target]
    split
    · exact after _ _
    · exact le_rfl
  by_cases high : x > limit
  · have no : ¬ x.val ≤ limit.val := by scalar_tac
    simp only [high,ite_true,WP.spec_ok,Heap,← exactEnd,ite_eq_right no]
  · have le : x.val ≤ limit.val := by scalar_tac
    simp only [ite_eq_right high,WP.spec_ok,Heap,← exactEnd,le,ite_true]
    exact ⟨x,rfl,rfl,(max_le_iff.mp reaches).1,(max_le_iff.mp reaches).2,le⟩

private theorem needSymbol (s : Stack) (reserved limit : Std.U64) :
    (do let r ← checked_align (core.cmp.impls.OrdU64.max s.top reserved) 4#u32
        let cf ← CoreOpsTry.branch r
        match cf with
        | .Continue val =>
          if val > limit then ok (core.result.Result.Err (toStr "linear memory overflow")) else ok (core.result.Result.Ok val)
        | .Break residual =>
          CoreOpsTry_traitFromResidualResult.from_residual Std.U64 (core.convert.FromSame Str) residual)
      ⦃ r => Heap s.top.val reserved.val true limit.val r ⦄ := by
  rcases alignedAt (core.cmp.impls.OrdU64.max s.top reserved) with ⟨e,over⟩ | ⟨x,e,eq⟩
  · rw [maximum] at over
    have lt := bounded limit
    have bad : ¬ aligned (max s.top.val reserved.val) 4 ≤ limit.val := by omega
    simp only [e,bind_ok,CoreOpsTry.branch,propagate,WP.spec_ok,Heap,target,ite_true,ite_eq_right bad]
  · simp only [e,bind_ok,CoreOpsTry.branch]
    exact checkEnd s.top.val reserved.val true x limit (by simpa only [maximum,target,ite_true] using eq)

theorem heap {T : Type} (scan : core.ops.function.FnOnce T Unit Bool) (context : T)
    (s : Stack) (reserved limit : Std.U64) (refers defines : Bool)
    (membership : refers = false → scan.call_once context () = ok defines) :
    Stack.heap_base scan s reserved refers context limit
      ⦃ r => Heap s.top.val reserved.val (refers || defines) limit.val r ⦄ := by
  cases refers
  · cases defines
    · simp only [Stack.heap_base,lift,bind_ok,Bool.false_eq_true,ite_false,membership rfl]
      exact checkEnd _ _ false _ limit (maximum _ _)
    · simp only [Stack.heap_base,lift,bind_ok,Bool.false_eq_true,ite_false,membership rfl,ite_true]
      exact needSymbol s reserved limit
  · simp only [Stack.heap_base,lift,bind_ok,ite_true]
    exact needSymbol s reserved limit

theorem placedHeap {T : Type} (scan : core.ops.function.FnOnce T Unit Bool) (context : T)
    (dataEnd size reserved limit : Std.U64) (first pic refers defines : Bool)
    (s : Stack) (placed : Stack.place dataEnd size first pic = ok (.Ok s))
    (membership : refers = false → scan.call_once context () = ok defines) :
    Stack.heap_base scan s reserved refers context limit
      ⦃ r => Heap (origin dataEnd first pic + size.val) reserved.val (refers || defines) limit.val r ⦄ := by
  have good := stack dataEnd size first pic
  rw [placed,WP.spec_ok] at good
  unfold Placed at good
  split at good
  · contradiction
  split at good
  · contradiction
  split at good
  · contradiction
  obtain ⟨t,eq,_,top,_⟩ := good
  cases eq
  rw [← top]
  exact heap scan context s reserved limit refers defines membership

#print axioms heap
#print axioms placedHeap
end Wasm.Room
