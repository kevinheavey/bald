import ShiftSearch
import ShiftMath

/-! Exact answer of the extracted function for every start and signed
offset. On smaller hosts, require a nonnegative query to fit usize. -/
open Aeneas Aeneas.Std Result coordinate
namespace Wasm.Shift

theorem point (start : Std.U32) (rows : Slice Row) (arg : Std.I64)
    (order : sorted rows.val) (fits : arg.val ≤ Std.Usize.max) :
    ∃ out, coordinate start rows arg = ok out ∧ correct (value start arg (selected arg rows)) out := by
  obtain ⟨a,b,add,plus,sub,minus,val⟩ := wide start arg (selected arg rows)
  obtain ⟨out,finish,ok⟩ := narrow b
  refine ⟨out,?_,val ▸ ok⟩
  have adds := And.intro add plus
  have subs := And.intro sub minus
  unfold coordinate
  split
  · rename_i neg
    have n : arg.val < 0 := neg
    rw [negative arg rows n] at subs
    simp only [lift,bind_ok,adds,subs,finish]
  · rename_i ge
    obtain ⟨k,run,h⟩ := choose arg rows order (le_of_not_gt ge) fits
    rw [run,bind_ok,lift,bind_ok,h]
    simp only [lift,bind_ok,adds,subs,finish]

theorem mapped (start : Std.U32) (rows : Slice Row) (arg : Std.I64) (edits : List Edit)
    (order : sorted rows.val) (table : Totals 0 edits rows.val)
    (wideHost : Std.Usize.max = 2^64-1) :
    ∃ out, coordinate start rows arg = ok out ∧
      correct ((start.val : Int) + arg.val - savings arg edits) out ∧
      ((∃ v, out = .Ok v) ↔ 0 ≤ (start.val : Int) + arg.val - savings arg edits ∧
        (start.val : Int) + arg.val - savings arg edits < (2 : Int)^64) := by
  have fits : arg.val ≤ Std.Usize.max := by rw [wideHost]; scalar_tac
  obtain ⟨out,run,h⟩ := point start rows arg order fits
  have s := sum arg table order
  have eq : (selected arg rows).val = savings arg edits := by
    unfold selected
    cases e : latest arg rows.val <;> simp [e] at s ⊢ <;> omega
  rw [value,eq] at h
  exact ⟨out,run,h,range _ _ h⟩

#print axioms point
#print axioms mapped
end Wasm.Shift
