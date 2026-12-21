import LimitPlan

/-! Prove agreement with the short-circuiting path without assuming
that the later fields were checked on that path. -/
open Aeneas Aeneas.Std Result limits
open Aeneas.Std.core.result.Result.Insts
namespace Wasm.Limits

def firstOr {α : Type} (xs : Errors) (v : Checked α) : Checked α :=
  match xs with
  | [] => v
  | e :: _ => .Err e

def verdict (x : LimitErrors) := firstOr (fields x) (formatted x)

theorem stop {α} (es : Errors) (v : Checked α) :
    finish first [] es v = (firstOr es v,first.state []) := by cases es <;> rfl

theorem fast (x : LimitErrors) :
    MemoryConfig.check_limits first.impl x.config x.heap_base x.memory64 x.shared x.pic
      (first.state []) = ok (verdict x,first.state []) := by
  have hp := positive x.config.page x.memory64
  have read := initial first (policy x) hp (want x) x.config.initial [] (by decide)
  have last := growthCheck first (policy x) hp (pages x) x.config.maximum x.shared x.pic
    [] (by decide)
  have final := formatCheck (policy x) hp (pages x) x.config.maximum (grow x)
  simp only [MemoryConfig.check_limits,new,heap first,stop,bind_ok,uncurry,verdict,fields]
  cases a : firstField x with
  | cons => simp only [a,List.cons_append,firstOr,CoreOpsTry.branch,propagate,bind_ok]
  | nil =>
    simp only [a,firstOr,CoreOpsTry.branch,read,stop,bind_ok,uncurry,List.nil_append]
    cases b : secondField x with
    | cons => simp only [b,List.cons_append,propagate,bind_ok]
    | nil =>
      simp only [b,firstOr,last,stop,bind_ok,uncurry,List.nil_append]
      cases c : thirdField x with
      | cons => simp only [c,propagate,bind_ok]
      | nil =>
        cases h : encoding x <;>
          simp only [c,final,bind_ok,formatted,h,descriptor,propagate]

def outcome (x : LimitErrors) : core.result.Result MemoryType LimitErrors :=
  match verdict x with
  | .Ok m => .Ok m
  | .Err _ => .Err x

theorem limits_eq (x : LimitErrors) :
    MemoryConfig.limits x.config x.heap_base x.memory64 x.shared x.pic =
      ok (outcome x) := by
  have h := fast x
  change MemoryConfig.check_limits FirstError.Insts.LimitsReport _ _ _ _ _ () =
    ok (verdict x,()) at h
  rw [MemoryConfig.limits,h,bind_ok]
  cases v : verdict x <;> simp [outcome,v]

#print axioms fast
#print axioms limits_eq
end Wasm.Limits
