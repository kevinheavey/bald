import LimitFirst

/-! Report each field error, or just the format error when every
field passed. An empty list means that Rust returned a descriptor. -/
open Aeneas Aeneas.Std Result limits alloc.vec
namespace Wasm.Limits

def reports (x : LimitErrors) : Errors :=
  match fields x with
  | [] => match encoding x with
    | .Ok () => []
    | .Err e => [e]
  | e :: es => e :: es

theorem length (x : LimitErrors) : (reports x).length ≤ 8 := by
  have h := count x
  unfold reports
  cases f : fields x with
  | nil => cases encoding x <;> simp
  | cons => rw [f] at h; exact h

theorem recorded (x : LimitErrors) : (output (reports x)).val = reports x :=
  output_eq _ (length x)

theorem diagnostics (x : LimitErrors) :
    LimitErrors.diagnostics x = ok (output (reports x)) := by
  have h := all x
  change MemoryConfig.check_limits alloc.vec.VecLimitError.Insts.LimitsReport
    _ _ _ _ _ (output []) = ok (formatted x,output (fields x)) at h
  have empty : Vec.with_capacity LimitError 8#usize = output [] := by
    apply Vec.ext
    rw [output_eq _ (by decide)]
    rfl
  rw [LimitErrors.diagnostics,empty,h,bind_ok,uncurry]
  have check : Vec.is_empty (output (fields x)) = ok (decide ((fields x).length = 0)) := by
    change ok (decide ((output (fields x)).val.length = 0)) = _
    rw [output_eq _ (count x)]
  rw [check,bind_ok]
  cases f : fields x with
  | cons => simp [reports,f]
  | nil =>
    cases e : encoding x <;> simp [formatted,reports,f,e,push [] _ (by decide)]

def answer (x : LimitErrors) : core.result.Result MemoryType (Vec LimitError) :=
  if (reports x).isEmpty then .Ok (descriptor x) else .Err (output (reports x))

theorem evaluate_eq (x : LimitErrors) :
    evaluate x.config x.heap_base x.memory64 x.shared x.pic = ok (answer x) := by
  rw [evaluate,limits_eq,bind_ok]
  cases f : fields x with
  | cons => simp [outcome,verdict,firstOr,answer,reports,f,diagnostics]
  | nil =>
    cases e : encoding x <;>
      simp [outcome,verdict,firstOr,formatted,answer,reports,f,e,diagnostics]

#print axioms length
#print axioms recorded
#print axioms diagnostics
#print axioms evaluate_eq
end Wasm.Limits
