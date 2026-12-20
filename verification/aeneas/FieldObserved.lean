import FieldDecode

/-! The same checks for the original symbolic inputs. The immediate
in a call is relative to the end of the four-byte field. -/
open Aeneas Aeneas.Std Result operands
namespace Evidence.Field

theorem pcPayload (s p : Std.U64) (a : Std.I64) (k : Std.U32) (kind : PC k) (x : Std.U32) :
    fields.decode k p a (core.num.U32.to_le_bytes x).to_slice ⦃ r =>
      r = some s ↔ Narrow true ((s.val : Int) + a.val - p.val) x.val ⦄ := by
  simpa only [read32] using (pc32 s p a k kind (core.num.U32.to_le_bytes x)).2

theorem absPayload (s p : Std.U64) (a : Std.I64) (k : Std.U32)
    (kind : k = 10#u32 ∨ Signed k) (x : Std.U32) :
    fields.decode k p a (core.num.U32.to_le_bytes x).to_slice ⦃ r =>
      r = some s ↔ Narrow (k != 10#u32) ((s.val : Int) + a.val) x.val ⦄ := by
  simpa only [read32] using (abs32 s p a k kind (core.num.U32.to_le_bytes x)).2

theorem fullPayload (s p : Std.U64) (a : Std.I64) (k : Std.U32) (kind : Full k) (x : Std.U64) :
    fields.decode k p a (core.num.U64.to_le_bytes x).to_slice ⦃ r =>
      r = some s ↔ x.val = word ((s.val : Int) + a.val - if k = 24#u32 then (p.val : Int) else 0) ⦄ := by
  simpa only [read64] using (full64 s p a k kind (core.num.U64.to_le_bytes x)).2

/-- An accepted direct call with addend −4 reaches the resolved symbol
from the next PC, including a backward jump across address zero. -/
theorem afterCall (s p : Std.U64) (k : Std.U32) (kind : PC k) (x : Std.U32)
    (accepted : fields.decode k p (-4)#i64 (core.num.U32.to_le_bytes x).to_slice = ok (some s)) :
    Std.U64.wrapping_add_signed (core.num.U64.wrapping_add p 4#u64)
      (offset (core.num.U32.to_le_bytes x)) = s := by
  have proof := pcPayload s p (-4)#i64 k kind x
  rw [accepted, WP.spec_ok] at proof
  have next : core.num.U64.wrapping_add p 4#u64 =
      core.num.U64.wrapping_sub p (IScalar.hcast .U64 (-4)#i64) := by
    apply UScalar.eq_of_val_eq
    rw [core.num.U64.wrapping_add_val_eq, UScalar.size_def, origin]
    change (p.val + 4) % 18446744073709551616 = word ((p.val : Int) - (-4))
    unfold word
    omega
  rw [next]
  apply UScalar.eq_of_val_eq
  rw [displaced,signRead,read32,recover]
  exact (narrowWord _ true _ (by scalar_tac)).mpr (proof.mp rfl)

#print axioms pcPayload
#print axioms absPayload
#print axioms fullPayload
#print axioms afterCall
end Evidence.Field
