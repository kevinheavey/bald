import ShiftPoint

/-! Three independent i32 savings always admit an i64 cumulative
table. The general theorem therefore covers the old symbolic fixture
without an assumption on the sums or on the result. -/
open Aeneas Aeneas.Std Result coordinate
namespace Wasm.Shift

theorem three (start : Std.U32) (arg : Std.I64) (i j k : Std.Usize)
    (a b c : Std.I32) (ij : i.val ≤ j.val) (jk : j.val ≤ k.val)
    (wideHost : Std.Usize.max = 2^64-1) :
    let edits : List Edit := [(i,a.val),(j,b.val),(k,c.val)]
    ∃ rows : Slice Row, Totals 0 edits rows.val ∧
      ∃ out, coordinate start rows arg = ok out ∧
        correct ((start.val : Int) + arg.val - savings arg edits) out := by
  intro edits
  let one : Std.I64 := IScalar.ofIntCore a.val (by scalar_tac)
  let two : Std.I64 := IScalar.ofIntCore (a.val+b.val) (by scalar_tac)
  let three : Std.I64 := IScalar.ofIntCore (a.val+b.val+c.val) (by scalar_tac)
  let rows : Slice Row := .from [(i,one),(j,two),(k,three)] (by scalar_tac)
  have valid : Totals 0 edits rows.val := by
    change Totals 0 [(i,a.val),(j,b.val),(k,c.val)] [(i,one),(j,two),(k,three)]
    refine .cons ?_ (.cons ?_ (.cons ?_ (.nil _)))
    all_goals simp [one,two,three,IScalar.ofInt_val_eq]
  have order : sorted rows.val := by
    change sorted [(i,one),(j,two),(k,three)]
    simp [sorted,ij,jk,ij.trans jk]
  obtain ⟨out,run,eq,_⟩ := mapped start rows arg edits order valid wideHost
  exact ⟨rows,valid,out,run,eq⟩

#print axioms three
end Wasm.Shift
