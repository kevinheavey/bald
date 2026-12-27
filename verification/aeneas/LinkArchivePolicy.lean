import LinkArchiveBuild
import NameKeys

/-! Check the three runtime guards. The missing count is computed
by saturating subtraction. Division avoids a machine-word product
even when the caller supplies the largest possible count. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Archive.Cache
set_option maxHeartbeats 2600000

def useful (enabled : Bool) (total rowed : Nat) :=
  enabled && decide ((total - rowed)*8 ≤ total)

private theorem missing (a b : Std.Usize) :
    (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  unfold core.num.Usize.saturating_sub UScalar.saturating_sub
  change (BitVec.ofNat UScalarTy.Usize.numBits (max 0 (a.val - b.val))).toNat = _
  rw [BitVec.toNat_ofNat,Nat.max_eq_right (Nat.zero_le _),Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.bv.isLt

theorem coverage (enabled : Bool) (n k : Std.Usize) :
    NameKeys.use_partition enabled n k = ok (useful enabled n.val k.val) := by
  cases enabled with
  | false => simp [NameKeys.use_partition,useful]
  | true =>
    obtain ⟨part,div,eq⟩ := UScalar.div_spec n (y := 8#usize) (by decide)
    simp only [NameKeys.use_partition,ite_true,lift,bind_ok,div,useful,Bool.true_and]
    have quo : part.val = n.val/8 := eq
    have iff : core.num.Usize.saturating_sub n k ≤ part ↔ (n.val - k.val)*8 ≤ n.val := by
      rw [UScalar.le_equiv,missing,quo]
      omega
    simp [iff]

theorem shape (ranges : Slice Std.Usize) (shards : Std.Usize) :
    NameKeys.valid_partition ranges shards =
      ok (if shards.val < ranges.val.length then decide ((ranges.val.length-1).isPowerOfTwo) else false) := by
  have len : (Slice.len ranges).val = ranges.val.length := by simp
  rw [NameKeys.valid_partition]
  by_cases big : shards.val < ranges.val.length
  · have gt : Slice.len ranges > shards := by
      rw [gt_iff_lt,UScalar.lt_equiv,len]
      exact big
    obtain ⟨n,sub,eq,_⟩ := Keys.returned (UScalar.sub_spec (x := Slice.len ranges) (y := 1#usize)
      (by rw [len]; simp; omega))
    rw [ite_eq_left gt,ite_eq_left big]
    dsimp only
    simp only [Keys.bothIndex sub,bind_ok]
    rw [core.num.Usize.is_power_of_two,
      UScalar.is_power_of_two,eq,len]
    rfl
  · have le : ¬Slice.len ranges > shards := by
      rw [gt_iff_lt,UScalar.lt_equiv,len]
      exact big
    rw [ite_eq_right le,ite_eq_right big]

theorem complete (t : Catalog) : NameKeys.valid_partition t.ranges 16#usize = ok true := by
  rw [shape]
  have len : t.ranges.val.length = 17 := by simp [Catalog.ranges]
  rw [len,Result.ok.injEq]
  decide

def matched (found : Option (Std.Usize × Std.Usize)) (count : Std.Usize) :=
  found.filter fun v => v.2 == count

theorem matching (found : Option (Std.Usize × Std.Usize)) (count : Std.Usize) :
    NameKeys.matching found count = ok (matched found count) := by
  cases found with
  | none => rfl
  | some p =>
    obtain ⟨ptr,n⟩ := p
    by_cases eq : n = count
    · simp [NameKeys.matching,matched,Option.filter,eq]
    · have neq : (n == count) = false := by simp [beq_eq_false_iff_ne,eq]
      simp [NameKeys.matching,matched,Option.filter,eq,neq]

end LinkReference.Archive.Cache
