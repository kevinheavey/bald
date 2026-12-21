import WrapTarget

/-! Search only the selected prefix. The query closure receives the
original name. Alias membership compares all suffix bytes for equality. -/
open Aeneas Aeneas.Std Result Wasm.Text wrap
namespace Wasm.Wrap

variable {T : Type} (cb : core.ops.function.FnOnce T Str Bool)

abbrev memberFn := WrapResolution.next.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared5StringBool cb
abbrev searchFn := WrapResolution.next.closure.Insts.CoreOpsFunctionFnOnceTupleShared2StrBool cb

theorem compare (s : Str) (x : String) :
    (memberFn cb).call_mut s x = ok (decide (owned x = bytes s),s) := by
  simp [
    WrapResolution.next.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared5StringBool.call_mut,
    alloc.string.String.Insts.CoreCmpPartialEqStr.eq,owned,bytes]

theorem member (state : WrapResolution) (s : Str) :
    (searchFn cb).call_once state s = ok (hit state.selected.val (bytes s)) := by
  have eq := core.slice.iter.IteratorSliceIter.any_eq (memberFn cb) s
    (fun x => decide (owned x = bytes s)) (compare cb s) state.selected.deref 0
  simp only [
    WrapResolution.next.closure.Insts.CoreOpsFunctionFnOnceTupleShared2StrBool.call_once,
    WrapResolution.names,ResolvedWraps.names,core.slice.Slice.iter,bind_ok]
  rw [eq,bind_ok]
  simp [hit,alloc.vec.Vec.deref]

theorem prior (state : WrapResolution) (s : Str) (x : String) (eq : bytes s = owned x) :
    core.option.Option.is_some_and (searchFn cb) (aliasOf s) state =
      ok (supported state.selected.val x) := by
  simp only [supported,← eq,← aliasBytes]
  cases aliasOf s with
  | none => rfl
  | some t => exact member cb state t

#print axioms compare
#print axioms member
#print axioms prior
end Wasm.Wrap
