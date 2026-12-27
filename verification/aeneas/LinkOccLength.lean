import OccData.Funs
import LinkKeyRebase

/-! The high bit is the key flag. All ones in the other bits mean
a side-table reference, so an ordinary name must be strictly shorter. -/
open Aeneas Aeneas.Std Result OccData
namespace LinkReference.Occurrence
set_option maxHeartbeats 2500000

def sentinel := 0x7fffffff#u32

theorem wrapped : OccNameLength.impl.WRAPPED = ok sentinel := by
  unfold OccNameLength.impl.WRAPPED sentinel
  rfl

theorem keyed : OccNameLength.impl.KEYED = ok 0x80000000#u32 := by
  unfold OccNameLength.impl.KEYED
  rfl

def tag (n : Std.U32) (hasKey : Bool) : Std.U32 :=
  if hasKey then n ||| 0x80000000#u32 else n

variable {n : Std.U32}

-- The debug assertion is present only in the checked translation.
attribute [local simp] wrapped massert in
theorem make (small : n.val < 2^31) (k : Bool) :
    OccNameLength.impl.new n k = ok (tag n k) := by
  have le : n.val ≤ sentinel.val := by change n.val ≤ 2^31 - 1; omega
  cases k <;> simp [OccNameLength.impl.new,keyed,tag,lift, *]

theorem clear (small : n.val < 2^31) (k : Bool) :
    tag n k &&& (~~~ 0x80000000#u32) = n := by
  cases k with
  | true => exact Keys.untagged n small
  | false =>
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow small

theorem length (small : n.val < 2^31) (k : Bool) :
    OccNameLength.impl.original_len (tag n k) =
      ok (if n = sentinel then none else some (UScalar.cast .Usize n)) := by
  simp only [OccNameLength.impl.original_len,keyed,wrapped,lift,bind_ok,clear small]
  split <;> rfl

theorem tagged (small : n.val < 2^31) (k : Bool) :
    (tag n k &&& 0x80000000#u32 != 0#u32) = k := by
  have zero : n &&& 0x80000000#u32 = 0#u32 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and]
    change n.val &&& 2^31 = 0
    rw [← Nat.and_two_pow_sub_one_of_lt_two_pow small,Nat.and_assoc,
      show (2^31 - 1 : Nat) &&& 2^31 = 0 by decide,Nat.and_zero]
  cases k with
  | false => simp [tag,zero]
  | true =>
    have eq : tag n true &&& 0x80000000#u32 = 0x80000000#u32 := by
      apply UScalar.eq_of_val_eq
      rw [tag,ite_eq_left rfl,UScalar.val_and,UScalar.val_or,Nat.and_or_distrib_right,← UScalar.val_and,zero]
      rfl
    rw [eq]
    decide

end LinkReference.Occurrence
