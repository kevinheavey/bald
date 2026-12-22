import LinkDecisionAssembly

/-! A request reads the window vector from the current fingerprint.
The regular form uses the high bit of the count for its width. -/
namespace LinkPatch.Builder
open Aeneas Aeneas.Std Result PatchPolicy.bald_input_patch_spans
open union

def top : Std.Usize := ⟨(1#usize).bv.shiftLeft (UScalarTy.Usize.numBits - 1)⟩

theorem widthBit : FOUR_BYTE = ok top := by
  have bits : core.num.Usize.BITS.val = UScalarTy.Usize.numBits := by
    simp [core.num.Usize.BITS]
  have positive : (1#u32).val ≤ core.num.Usize.BITS.val := by
    rw [bits,UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h|h <;> rw [h] <;> decide
  have step : WP.spec (core.num.Usize.BITS - 1#u32)
      (fun x => x.val = core.num.Usize.BITS.val - (1#u32).val ∧ (1#u32).val ≤ core.num.Usize.BITS.val) :=
    U32.sub_spec positive
  obtain ⟨s,call,e⟩ : ∃ s, (core.num.Usize.BITS - 1#u32) = ok s ∧ s.val = UScalarTy.Usize.numBits - 1 := by
    generalize h : core.num.Usize.BITS - 1#u32 = r at *
    cases r <;> simp_all
  have lt : s.val < UScalarTy.Usize.numBits := by
    rw [e,UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h|h <;> rw [h] <;> decide
  unfold FOUR_BYTE
  rw [call,bind_ok]
  change UScalar.shiftLeft 1#usize s.val = _
  rw [UScalar.shiftLeft,ite_eq_left lt,e]
  rfl

def view : WindowUnion → WindowView
  | .Explicit v => .Explicit v.deref
  | .Regular r => .Regular r
  | .Empty => .Explicit (Aeneas.Std.Array.empty PatchWindow).to_slice

def length : WindowView → Std.Usize
  | .Explicit v => Slice.len v
  | .Regular r => r.count &&& ~~~top

theorem viewed (u : WindowUnion) : WindowUnion.impl.view u = ok (view u) := by
  cases u <;> simp [WindowUnion.impl.view,view,lift]

theorem counted (v : WindowView) : WindowView.impl.len v = ok (length v) := by
  cases v <;> simp [WindowView.impl.len,length,widthBit,lift]

end LinkPatch.Builder
#print axioms LinkPatch.Builder.viewed
#print axioms LinkPatch.Builder.counted
