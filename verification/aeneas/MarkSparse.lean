import MarkPush
import MarkLayout

/-! Every iteration removes exactly the emitted column. The remaining
population is a decreasing measure and accounts for all future pushes. -/
open Aeneas Aeneas.Std Result bitmap
namespace Wasm.Marks

def sparse (watch : Bool) (cap r a : Std.Usize) (v : Output) (w : Std.U64) :=
  loop (fun (v,w) => pushStep watch cap r a v w) (v,w)

theorem sparseCalls (cap r a : Std.Usize) (v : Output) (w : Std.U64) :
    Reachable.materialize_bits_loop0_loop0_loop0 v r a w = sparse false cap r a v w ∧
    Reachable.audit_bits_loop0_loop0_loop0 cap v r a w = sparse true cap r a v w :=
  ⟨rfl,rfl⟩

theorem projection (v : Output) : (project v).length = v.val.length := List.length_map _

theorem drain (watch : Bool) (cap r a : Std.Usize) (v : Output) (w : Std.U64)
    (valid : ∀ i ∈ hot w.bv, a.val + i ≤ Usize.max)
    (space : v.val.length + (hot w.bv).length ≤ cap.val) :
    ∃ out, sparse watch cap r a v w = ok out ∧
      project out = project v ++ row r.val ((hot w.bv).map (a.val + ·)) := by
  generalize eq : hot w.bv = xs at valid space ⊢
  unfold sparse
  induction xs generalizing w v with
  | nil =>
    have zero : w = 0#u64 := by
      by_contra ne
      have nz : w.bv ≠ 0 := fun h => ne ((UScalar.eq_equiv_bv_eq _ _).mpr h)
      have := picked nz
      simp [eq] at this
    subst w
    refine ⟨v,?_,by simp [row]⟩
    rw [loop.eq_def]
    simp [stopPush]
  | cons i xs ih =>
    have nz : w.bv ≠ 0 := by
      intro zero
      rw [zero,cold] at eq
      contradiction
    have peels := (peel nz).symm.trans eq
    obtain ⟨rfl,rest⟩ := List.cons.inj peels
    simp only [List.forall_mem_cons] at valid
    simp only [List.length_cons] at space
    obtain ⟨mid,step,get⟩ := emit watch cap r a v w nz valid.1 (by omega)
    have more : mid.val.length + xs.length ≤ cap.val := by
      have e := congrArg List.length get
      simp only [projection,List.length_append,List.length_cons,List.length_nil] at e
      omega
    obtain ⟨out,run,items⟩ := ih mid (shrink w) rest valid.2 more
    refine ⟨out,?_,?_⟩
    · rw [loop.eq_def]
      simp only [step,bind_ok]
      exact run
    · simp [items,get,row]

#print axioms sparseCalls
#print axioms projection
#print axioms drain
end Wasm.Marks
