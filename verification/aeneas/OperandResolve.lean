import OperandDecision

/-! A single resolution checks every field, even on failure. -/
open Aeneas Aeneas.Std Result limits limits.args
namespace Wasm.Operands

theorem maximum_eq (fixed : Bool) (max : Option Positive) :
    (if fixed then
       match max with
       | none => do
         let m ← if fixed then ok Maximum.Fixed else ok Maximum.Automatic
         ok (some m)
       | some _ => ok none
     else do
       let m ←
         match max with
         | none => if fixed then ok Maximum.Fixed else ok Maximum.Automatic
         | some n => ok (Maximum.Bytes n)
       ok (some m)) = ok (maximum fixed max) := by
  cases fixed <;> cases max <;> simp [maximum]

private theorem via {A B : Type} {r : Result A} {f : A → Result B} {target : Result B}
    (x : A) (h : r = ok x) (next : f x = target) : Aeneas.Std.bind r f = target := by
  rw [h, bind_ok, next]

theorem resolve (w : Words) (fixed : Bool) :
    Requests.resolve (requests w fixed) = ok (decision w fixed) := by
  have eq : (requests w fixed).fixed = fixed := rfl
  rw [Requests.resolve, untouched]
  rw [record]
  case free => rfl
  simp only [bind_ok, uncurry]
  rw [record]
  case free => rfl
  simp only [bind_ok, uncurry, nonzero]
  rw [record]
  case free => rfl
  simp only [bind_ok, uncurry]
  rw [record]
  case free => rfl
  simp only [bind_ok, uncurry, eq, lift, marked]
  refine via (format w) ?_ ?_
  · exact pages (numeric 65536#u64 w.page)
  refine via (cap w fixed) ?_ ?_
  · exact maximum_eq fixed (positive (numeric 0#u64 w.maximum))
  change (match format w with
    | none => ok (core.result.Result.Err (errors w fixed))
    | some p =>
      match cap w fixed with
      | none => ok (core.result.Result.Err (errors w fixed))
      | some m =>
        if failed (flags w) then ok (core.result.Result.Err (errors w fixed))
        else ok (core.result.Result.Ok (config w p m))) = _
  unfold decision
  cases failed (flags w) <;> cases format w <;> cases cap w fixed <;> rfl

#print axioms maximum_eq
#print axioms resolve

end Wasm.Operands
