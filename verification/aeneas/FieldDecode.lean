import FieldBytes

/-! Decode a fixed-width field and compare against a forward relocation.
The payload need not already be the bytes of a valid relocation. -/
open Aeneas Aeneas.Std Result operands
namespace Evidence.Field
set_option maxHeartbeats 2000000

def PC (k : Std.U32) : Prop := k = 2#u32 ∨ k = 4#u32
def Signed (k : Std.U32) : Prop := k = 11#u32 ∨ k = 23#u32 ∨ k = 21#u32
def Full (k : Std.U32) : Prop := k = 1#u32 ∨ k = 17#u32 ∨ k = 18#u32 ∨ k = 24#u32

private theorem signedCriterion (s : Std.U64) (a : Std.I64) (b : Four) :
    (core.num.U64.wrapping_sub (IScalar.hcast .U64 (offset b)) (IScalar.hcast .U64 a)).val =
      s.val ↔ Narrow true ((s.val : Int) + a.val) (core.num.U32.from_le_bytes b).val := by
  rw [absolute _ _ _ (cast _),signRead,recover]
  simp only [sub_zero]
  exact narrowWord _ true _ (by scalar_tac)

/-- X133. Either direct PC-relative encoding sign extends its four bytes. -/
theorem pc32 (s p : Std.U64) (a : Std.I64) (k : Std.U32) (kind : PC k) (b : Four) :
    fields.width k = ok (some 4#usize) ∧
    (fields.decode k p a b.to_slice ⦃ r => r = some s ↔
      Narrow true ((s.val : Int) + a.val - p.val) (core.num.U32.from_le_bytes b).val ⦄) := by
  have h : (Std.U64.wrapping_add_signed (core.num.U64.wrapping_sub p (IScalar.hcast .U64 a))
      (offset b)).val = s.val ↔
      Narrow true ((s.val : Int) + a.val - p.val) (core.num.U32.from_le_bytes b).val := by
    rw [displaced, signRead, recover]
    exact narrowWord _ true _ (by scalar_tac)
  rcases kind with rfl|rfl <;> refine ⟨by
    simp [fields.width, is_got, instruction.is_got, instruction.is_gottpoff,
      tls.paired, UScalar.ofNatCore],?_⟩ <;>
    unfold fields.decode <;> simp only [lift,bind_ok] <;> split <;> try contradiction
  all_goals
    simp only [asArray,core.result.Result.ok,bind_ok,core.option.Try.branch,tested]
    exact h

/-- X134. ABS32 zero extends. ABS32S, TPOFF32 and DTPOFF32 sign extend. -/
theorem abs32 (s p : Std.U64) (a : Std.I64) (k : Std.U32)
    (kind : k = 10#u32 ∨ Signed k) (b : Four) :
    fields.width k = ok (some 4#usize) ∧
    (fields.decode k p a b.to_slice ⦃ r => r = some s ↔
      Narrow (k != 10#u32) ((s.val : Int) + a.val) (core.num.U32.from_le_bytes b).val ⦄) := by
  rcases kind with rfl|rfl|rfl|rfl <;> refine ⟨by
    simp [fields.width, is_got, instruction.is_got, instruction.is_gottpoff,
      tls.paired, UScalar.ofNatCore],?_⟩ <;>
    unfold fields.decode <;> simp only [lift,bind_ok] <;> split <;> try contradiction
  all_goals simp only [asArray,core.result.Result.ok,bind_ok,core.option.Try.branch,tested]
  · rw [absolute _ _ _ (value32 b),recover]
    simp only [sub_zero]
    exact narrowWord _ false _ (by scalar_tac)
  all_goals exact signedCriterion s a b

/-- X135. Full-width encodings accept exactly the forward expression
reduced modulo 2^64, even if it crosses zero in either direction. -/
theorem full64 (s p : Std.U64) (a : Std.I64) (k : Std.U32) (kind : Full k) (b : Eight) :
    fields.width k = ok (some 8#usize) ∧
    (fields.decode k p a b.to_slice ⦃ r => r = some s ↔
      (core.num.U64.from_le_bytes b).val =
        word ((s.val : Int) + a.val - if k = 24#u32 then (p.val : Int) else 0) ⦄) := by
  rcases kind with rfl|rfl|rfl|rfl <;> refine ⟨rfl,?_⟩ <;>
    unfold fields.decode <;> simp only [lift,bind_ok] <;> split <;> try contradiction
  all_goals simp only [asArray,core.result.Result.ok,bind_ok,core.option.Try.branch,tested]
  all_goals
    first
    | rw [absolute _ _ _ (value64 _), recover, ← value64, ite_eq_right (by decide)]
    | rw [relative, recover, ← value64, ite_true]
    exact eq_comm

#print axioms pc32
#print axioms abs32
#print axioms full64
end Evidence.Field
