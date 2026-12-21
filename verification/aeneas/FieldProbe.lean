import FieldWindow

/-! The predicate on a map lookup agrees with the interval test on
the corresponding relocation. The closure itself does not change. -/
open Aeneas Aeneas.Std Result overlap
open core.iter.traits.iterator
namespace Wasm.Overlap

private theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

variable {F : Type} (fn : core.ops.function.Fn F Std.Usize (Option Std.Usize)) (f : F)
abbrev probe := indexed_overlap.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool fn

theorem test (rs : List Row) (start : Std.Usize) (lookup : Width)
    (okRows : valid rs) (db : indexes rs lookup)
    (i : Std.Usize) (call : fn.call f i = ok (lookup i)) :
    (probe fn).call_mut (f,start) i = ok (touches start lookup i,(f,start)) := by
  cases hit : lookup i with
  | none =>
    simp [indexed_overlap.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut,
      call,hit,core.option.Option.is_some_and,touches]
    rfl
  | some n =>
    have fits : i.val + n.val ≤ Usize.max := (okRows _ ((db i n).mp hit)).2.2
    obtain ⟨z,run,add⟩ := returned (Std.Usize.add_spec (x := i) (y := n) fits)
    simp [indexed_overlap.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut,
      call,hit,core.option.Option.is_some_and,
      indexed_overlap.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once,
      OverflowMode.liftAddSize run,touches,add]
    rfl

#print axioms test
end Wasm.Overlap
