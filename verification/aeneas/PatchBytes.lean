import FieldWords

/-! Fixed-width values in a saved WebAssembly patch. The two length
fields and the offset are encoded as u64 on both Rust pointer widths. -/
open Aeneas Aeneas.Std Result
namespace Wasm.Patch

abbrev Bytes := Slice Std.U8
abbrev Data := alloc.vec.Vec Std.U8
abbrev Record := Std.Array Std.U8 21#usize

def word (n : Std.Usize) := core.num.U64.to_le_bytes (UScalar.cast .U64 n)

private theorem signedCast {m n : Nat} (h : m = n) (x : BitVec m) :
    (x.cast h).toInt = x.toInt := by subst n; rfl

theorem signed (d : Std.I64) :
    core.num.I64.from_le_bytes (core.num.I64.to_le_bytes d) = d := by
  apply IScalar.eq_of_val_eq
  change ((BitVec.fromLEBytes ((core.num.I64.to_le_bytes d).val.map Std.U8.bv)).cast
    (by simp) : BitVec 64).toInt = _
  rw [signedCast,core.num.I64.to_le_bytes,Array.from_val,List.map_map]
  change (BitVec.fromLEBytes (d.bv.toLEBytes.map id)).toInt = _
  rw [List.map_id,BitVec.fromLEBytes_toLEBytes (by decide),signedCast]
  rfl

theorem widen (n : Std.Usize) : (UScalar.cast .U64 n).val = n.val := by
  have limit : Std.Usize.max ≤ Std.U64.max := by
    rcases Std.Usize.bounds_eq with h | h
    · rw [h]
      scalar_tac
    · exact h.le
  have h := UScalar.cast_inBounds_spec (src_ty := .Usize) (tgt_ty := .U64) n (by scalar_tac)
  simp only [lift, WP.spec_ok] at h
  exact h

theorem readSize (n : Std.Usize) :
    core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from (UScalar.cast .U64 n)
      = ok (.Ok n) := by
  unfold core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from core.num.tryFromUScalar
  split
  · congr 2
    apply UScalar.eq_of_val_eq
    have h := UScalar.cast_inBounds_spec (src_ty := .U64) (tgt_ty := .Usize)
      (UScalar.cast .U64 n) (by rw [widen]; scalar_tac)
    simp only [lift,WP.spec_ok,widen] at h
    exact h
  · rename_i tooLarge
    rw [widen] at tooLarge
    scalar_tac

theorem readWord (n : Std.Usize) :
    core.num.U64.from_le_bytes (word n) = UScalar.cast .U64 n :=
  Evidence.Field.read64 _

end Wasm.Patch
