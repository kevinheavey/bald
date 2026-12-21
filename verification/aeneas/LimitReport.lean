import Limits

/-! The hot path stops at the first bad field. The cold path must
append every message, in the same order. Both run the same checker. -/
open Aeneas Aeneas.Std Result limits alloc.vec
open Aeneas.Std.core.result.Result.Insts
namespace Wasm.Limits

abbrev Errors := List LimitError
abbrev Checked (α : Type) := core.result.Result α LimitError
abbrev Request := core.num.nonzero.NonZero Std.U64 core.num.niche_types.NonZeroU64Inner
abbrev bytes (n : Request) : Std.U64 := n.inner.val

theorem propagate (α : Type) (e : LimitError) :
    CoreOpsTry_traitFromResidualResult.from_residual α (core.convert.FromSame LimitError) (.Err e) =
      ok (.Err e) :=
  bind_ok e (fun v => ok (core.result.Result.Err v : Checked α))

structure Sink (S : Type) where
  impl : Report S
  early : Bool
  state : Errors → S
  emit : ∀ xs e, xs.length < 8 →
    impl.emit (state xs) e =
      ok (if early then (.Err e, state xs) else (.Ok (), state (xs ++ [e])))

def first : Sink FirstError :=
  ⟨FirstError.Insts.LimitsReport, true, fun _ => (), fun _ _ _ => rfl⟩

def output (xs : Errors) : Vec LimitError :=
  if h : xs.length ≤ Std.Usize.max then Vec.from xs h else Vec.new _

theorem output_eq (xs : Errors) (h : xs.length ≤ 8) : (output xs).val = xs := by
  have size : 8 ≤ Std.Usize.max := by scalar_tac
  rw [output,dite_eq_left (h.trans size)]
  exact Vec.from_val _ _

theorem push (xs : Errors) (e : LimitError) (h : xs.length < 8) :
    Vec.push (output xs) e = ok (output (xs ++ [e])) := by
  have len : (output xs).val.length < Std.Usize.max := by
    rw [output_eq xs (by omega)]
    exact lt_of_lt_of_le h (by scalar_tac)
  have spec := Vec.push_spec (output xs) e len
  cases run : Vec.push (output xs) e <;> rw [run] at spec
  · rw [WP.spec_ok] at spec
    congr 1
    apply Vec.ext
    rw [spec,output_eq xs (by omega),output_eq (xs ++ [e]) (by simp; omega)]
  all_goals simp at spec

def collect : Sink (Vec LimitError) where
  impl := alloc.vec.VecLimitError.Insts.LimitsReport
  early := false
  state := output
  emit xs e h := by
    simp only [alloc.vec.VecLimitError.Insts.LimitsReport.emit]
    rw [push xs e h,bind_ok]
    rfl

def finish {S α : Type} (s : Sink S) (xs es : Errors) (x : Checked α) :
    Checked α × S :=
  match s.early, es with
  | true, e :: _ => (.Err e,s.state xs)
  | _, _ => (x,s.state (xs ++ es))

#print axioms push
#print axioms collect
end Wasm.Limits
