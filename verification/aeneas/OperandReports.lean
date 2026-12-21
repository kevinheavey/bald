import OperandMessages

open Aeneas Aeneas.Std Result limits limits.args
namespace Wasm.Operands

theorem emit (w : Words) (fixed : Bool) (k : Operand) :
    args.Errors.error (errors w fixed) k = ok (blame k (w.read k)) := by
  have atIndex : (flags w).read k = bad (w.read k) := by cases k <;> rfl
  simp only [args.Errors.error, errors, ← Fields.index.eq_def, lift, bind_ok, Fields.get,
    atIndex, stored]
  cases h : w.read k with
  | none => rfl
  | some s => cases hs : count s <;> simp [blame, bad, hs]

theorem slots_eq (w : Words) (fixed : Bool) :
    args.Errors.diagnostics (errors w fixed) =
      ok (core.iter.adapters.flatten.Flatten.start (n := 6#usize) (slots w fixed)) := by
  simp only [args.Errors.diagnostics,emit,bind_ok,core.bool.Bool.then_some,
    core.array.iter.IntoIter.into_iter,core.iter.traits.iterator.Iterator.flatten.default,
    core.iter.adapters.flatten.Flatten.start]
  simp [errors,slots,conflict,Fields.read]

#print axioms emit
#print axioms slots_eq

end Wasm.Operands
