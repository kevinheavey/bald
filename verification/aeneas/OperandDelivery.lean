import OperandChoice
import OperandReports

/-! The iterator crosses the public boundary here. Check every
collected diagnostic, including the order of multiple failures. -/
open Aeneas Aeneas.Std Result limits limits.args
open core.iter.adapters.flatten
namespace Wasm.Operands

theorem deliver (w : Words) (fixed : Bool) :
    (messages w fixed = [] ∧ ∃ page max,
      format w = some page ∧ cap w fixed = some max ∧
      query (requests w fixed) = ok (.Ok (config w page max))) ∨
    (messages w fixed ≠ [] ∧ ∃ diagnostics,
      query (requests w fixed) = ok (.Err diagnostics) ∧
      diagnostics.val = messages w fixed ∧ diagnostics.val.length ≤ 5) := by
  rcases choose w fixed with ⟨no,p,m,hp,hm,run⟩ | ⟨bad,run⟩
  · exact .inl ⟨no,p,m,hp,hm,by simp only [query,run,bind_ok]⟩
  · obtain ⟨v,read,contents⟩ := Flatten.collect
      (Array.make 6#usize (slots w fixed) (by simp [slots]))
    rw [Array.make_val] at read contents
    have eq : v.val = messages w fixed := contents
    refine .inr ⟨bad,v,?_,eq,by rw [eq];exact atMostFive _ _⟩
    simp only [query,run,bind_ok,slots_eq]
    unfold Flatten.options at read
    rw [read]
    simp only [bind_ok]

def resolveEdits (xs : List Edit) : Result (core.result.Result MemoryConfig (alloc.vec.Vec args.Error)) := do
  let req ← execute xs
  query req

theorem fromEdits (xs : List Edit) :
    ∃ w : Words, (∀ k, w.read k = last xs k) ∧
      ((messages w (locked xs) = [] ∧ ∃ p m,
         format w = some p ∧ cap w (locked xs) = some m ∧
         resolveEdits xs = ok (.Ok (config w p m))) ∨
       (∃ ds, resolveEdits xs = ok (.Err ds) ∧ ds.val = messages w (locked xs) ∧
         ds.val ≠ [] ∧ ds.val.length ≤ 5)) := by
  obtain ⟨w,run,lastEdit⟩ := inputs xs
  refine ⟨w,lastEdit,?_⟩
  simp only [resolveEdits,run,bind_ok]
  rcases deliver w (locked xs) with success | ⟨bad,ds,queryResult,eq,bound⟩
  · exact .inl success
  · exact .inr ⟨ds,queryResult,eq,by rw [eq];exact bad,bound⟩

#print axioms deliver
#print axioms fromEdits

end Wasm.Operands
