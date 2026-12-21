import OperandDelivery
import LimitAccess

/-! End-to-end classification of command-line memory requests.
Reject invalid text before applying the size and format rules. -/
open Aeneas Aeneas.Std Result limits
namespace Wasm.Operands

inductive Response where
  | syntaxErrors (ds : alloc.vec.Vec args.Error)
  | layoutErrors (ds : alloc.vec.Vec LimitError)
  | ready (descriptor : MemoryType)

def process (xs : List Edit) (base : Std.U64) (wide shared pic : Bool) : Result Response := do
  let r ← resolveEdits xs
  match r with
  | .Err ds => ok (.syntaxErrors ds)
  | .Ok c =>
    let d ← MemoryConfig.limits c base wide shared pic
    match d with
    | .Err e =>
      let ds ← LimitErrors.diagnostics e
      ok (.layoutErrors ds)
    | .Ok m => ok (.ready m)

def ResultOf (x : LimitErrors) : Response → Prop
  | .syntaxErrors _ => False
  | .layoutErrors ds =>
    ¬ Limits.Fits x ∧ ds.val = Limits.reports x ∧ ds.val ≠ [] ∧ ds.val.length ≤ 8
  | .ready m =>
    Limits.Fits x ∧ ∃ lo hi, observe m = ok (lo,hi,x.config.page,x.memory64,x.shared) ∧
      lo.val = Limits.initialPages x ∧ hi.map UScalar.val = Limits.maxPages x

theorem layoutAfterEdits (xs : List Edit) (base : Std.U64) (wide shared pic : Bool) :
    ∃ w : Words, (∀ k, w.read k = last xs k) ∧
      ((∃ ds, process xs base wide shared pic = ok (.syntaxErrors ds) ∧
          ds.val = messages w (locked xs) ∧ ds.val ≠ [] ∧ ds.val.length ≤ 5) ∨
       (messages w (locked xs) = [] ∧ ∃ p m result,
          format w = some p ∧ cap w (locked xs) = some m ∧
          process xs base wide shared pic = ok result ∧
          ResultOf ⟨config w p m,base,wide,shared,pic⟩ result)) := by
  obtain ⟨w,latest,answer⟩ := fromEdits xs
  refine ⟨w,latest,?_⟩
  rcases answer with ⟨clean,p,m,hp,hm,run⟩ | ⟨ds,run,eq,bad,bound⟩
  · refine .inr ⟨clean,p,m,?_⟩
    rcases Limits.publicLayout ⟨config w p m,base,wide,shared,pic⟩ with
        ⟨fits,d,lo,hi,make,read,low,high⟩ | ⟨fails,e,ds,make,read,eq,bad,bound⟩
    · exact ⟨.ready d,hp,hm,by simp only [process,run,bind_ok,make],fits,lo,hi,read,low,high⟩
    · exact ⟨.layoutErrors ds,hp,hm,by simp only [process,run,bind_ok,make,read],fails,eq,bad,bound⟩
  · exact .inl ⟨ds,by simp only [process,run,bind_ok],eq,bad,bound⟩

#print axioms layoutAfterEdits

end Wasm.Operands
