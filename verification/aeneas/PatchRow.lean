import Patch
import PatchBytes

/-! Each row is one tag, eight offset bytes, four index bytes and
eight signed addend bytes. The field width is selected by the tag. -/
open Aeneas Aeneas.Std Result patch
namespace Wasm.Patch

def width (kind : Std.U8) : Std.Usize :=
  match kind with
  | 2#uscalar | 5#uscalar | 8#uscalar | 9#uscalar | 13#uscalar | 23#uscalar | 26#uscalar => 4#usize
  | 16#uscalar | 19#uscalar | 22#uscalar | 27#uscalar => 8#usize
  | 14#uscalar | 15#uscalar | 17#uscalar | 18#uscalar | 24#uscalar | 25#uscalar => 10#usize
  | _ => 5#usize

def Fits (len : Nat) (r : Reloc) : Prop :=
  r.kind.val ≤ 27 ∧ r.offset.val + (width r.kind).val ≤ len

instance (len r) : Decidable (Fits len r) := by unfold Fits; infer_instance

private def bytes : RelocEncoding → Std.Usize
  | .Fixed32 => 4#usize
  | .Fixed64 => 8#usize
  | .Leb32 => 5#usize
  | .Leb64 => 10#usize

private theorem measure (e : RelocEncoding) : RelocEncoding.width e = ok (bytes e) := by
  unfold RelocEncoding.width
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  have h := UScalar.cast_inBounds_spec (src_ty := .U8) (tgt_ty := .Usize)
    (Discriminant.read_discriminant e) (by scalar_tac)
  simp only [lift,WP.spec_ok] at h
  rw [h]
  cases e <;> simp [Discriminant.read_discriminant,RelocEncoding.read_discriminant,bytes]

theorem select (k : Std.U8) : Reloc.width_for k = ok (width k) := by
  unfold Reloc.width_for RelocEncoding.for_kind width
  split <;> simp [measure,bytes]

def record (r : Reloc) : Record :=
  Std.Array.from (r.kind :: ((word r.offset).val ++ (core.num.U32.to_le_bytes r.index).val ++
      (core.num.I64.to_le_bytes r.addend).val)) (by simp)

def packed (rs : List Reloc) := rs.flatMap (fun r => (record r).val)

theorem packedLength (rs : List Reloc) :
    (packed rs).length = 21 * rs.length := by
  induction rs with
  | nil => simp [packed]
  | cons r rs ih =>
    change ((record r).val ++ packed rs).length = _
    simp [ih,Nat.mul_add, Nat.add_comm]

def wire (body : Bytes) (rs : Slice Reloc) :=
  (word body.len).val ++ body.val ++ (word rs.len).val ++ packed rs.val

theorem wireLength (body : Bytes) (rs : Slice Reloc) :
    (wire body rs).length = 16 + body.val.length + 21 * rs.val.length := by
  simp [wire,packedLength]
  omega

#print axioms select

end Wasm.Patch
