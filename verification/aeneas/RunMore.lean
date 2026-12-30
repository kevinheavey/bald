import RunForward
import ParLaws

/-! More that `forward` can use: other arithmetic, and sorts of a few items. -/
open Aeneas Aeneas.Std Result
namespace RunForward

theorem empty_sort {T : Type} {ord : core.cmp.Ord T} {below h} (o : core.slice.Slice.SortOrder ord below) :
    core.slice.Slice.sort_unstable ord (Slice.from [] h) = ok (Slice.from [] h) := by
  obtain ⟨out,run,perm,-⟩ := Straight.result (core.slice.Slice.sort_unstable.spec ord (Slice.from [] h) below o)
  rw [run]
  rw [Slice.from_val] at perm
  exact congrArg ok (Slice.ext _ _ (by rw [perm.eq_nil,Slice.from_val]))

theorem one_sort {T : Type} {cmp : T → T → Result Ordering} {x : T} {h} (same : cmp x x = ok .eq) :
    bald_par.sort.stable cmp (Slice.from [x] h) = ok (Slice.from [x] h) := by
  obtain ⟨out,run,is⟩ := ParLaws.stable_ok (s := Slice.from [x] h) (ParLaws.order_nat (fun _ => 0) (by
    rw [Slice.from_val]; intro a ha b hb; cases List.mem_singleton.mp ha; cases List.mem_singleton.mp hb; exact same))
  rw [run]
  exact congrArg ok (Slice.ext _ _ (by rw [is,Slice.from_val,List.mergeSort_singleton]))

/-- Numbers are sorted. -/
theorem numbers_sort {l l' : List Std.Usize} {h} (perm : l'.Perm l) (sorted : l'.Pairwise (·.val ≤ ·.val)) :
    bald_par.sort.unstable (liftFun2 core.cmp.impls.OrdUsize.cmp) (Slice.from l h) = ok (Slice.from l' (by rw [perm.length_eq]; exact h)) := by
  obtain ⟨out,run,same,order⟩ := ParLaws.unstable_ok (s := Slice.from l h) (ParLaws.order_nat (cmp := liftFun2 core.cmp.impls.OrdUsize.cmp) (·.val) fun _ _ _ _ => rfl)
  rw [run]
  rw [Slice.from_val] at same
  refine congrArg ok (Slice.ext _ _ ?_)
  rw [Slice.from_val]
  exact (same.trans perm.symm).eq_of_pairwise (fun _ _ _ _ ab ba => UScalar.eq_of_val_eq (Nat.le_antisymm ab ba)) (order.imp fun h => by simpa using h) sorted

theorem capped {ty : UScalarTy} {a b : Nat} {ha hb} (h : a+b < 2^ty.numBits) :
    UScalar.saturating_add (UScalar.ofNatCore (ty := ty) a ha) (UScalar.ofNatCore b hb) = UScalar.ofNatCore (a+b) h := by
  apply UScalar.eq_of_val_eq; rw [UScalar.ofNatCore_val_eq]; unfold UScalar.saturating_add
  show (BitVec.ofNat ty.numBits _).toNat = _
  rw [UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, BitVec.toNat_ofNat, Nat.min_eq_right (by simp only [UScalar.max]; omega), Nat.mod_eq_of_lt h]

theorem divide {ty : UScalarTy} {a b : Nat} {ha hb} (h : b ≠ 0) : (UScalar.ofNatCore (ty := ty) a ha / UScalar.ofNatCore (ty := ty) b hb : Result (UScalar ty)) =
    ok (UScalar.ofNatCore (a/b) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)) := by
  obtain ⟨m, run, is⟩ := UScalar.div_spec (UScalar.ofNatCore (ty := ty) a ha) (y := UScalar.ofNatCore b hb) (by rw [UScalar.ofNatCore_val_eq]; exact h)
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [is, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq]))
theorem max32 : core.num.U32.MAX = UScalar.ofNatCore (ty := .U32) 4294967295 (by decide) := by
  apply UScalar.eq_of_val_eq; rw [UScalar.ofNatCore_val_eq]; rfl

theorem halfBy {t : UScalarTy} {i a : Nat} {hi ha} (h : i < 64) : (UScalar.ofNatCore (ty := .U64) a ha >>> UScalar.ofNatCore (ty := t) i hi : Result Std.U64) =
    ok (num .U64 (a / 2^i) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)) := by
  obtain ⟨m, run, is, -⟩ := Straight.result (UScalar.ShiftRight_spec (num .U64 a ha) (UScalar.ofNatCore (ty := t) i hi) (by rw [UScalar.ofNatCore_val_eq]; exact h))
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [is, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, Nat.shiftRight_eq_div_pow]))
theorem doubleBy {t : UScalarTy} {i a : Nat} {hi ha} (h : i < 64) (small : a * 2^i ≤ 18446744073709551615) : (UScalar.ofNatCore (ty := .U64) a ha <<< UScalar.ofNatCore (ty := t) i hi : Result Std.U64) =
    ok (num .U64 (a * 2^i) (Nat.lt_succ_of_le small)) := by
  obtain ⟨m, run, is, -⟩ := Straight.result (UScalar.ShiftLeft_spec (num .U64 a ha) (UScalar.ofNatCore (ty := t) i hi) _ (by rw [UScalar.ofNatCore_val_eq]; exact h) rfl)
  rw [run]
  refine congrArg ok (UScalar.eq_of_val_eq ?_)
  rw [is, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by rw [show UScalar.size .U64 = 18446744073709551616 by simp [Std.U64.size, Std.U64.numBits]]; exact Nat.lt_succ_of_le small)

theorem product {a b : Nat} {ha hb} (h : a*b ≤ 4294967295) : (num .Usize a ha * num .Usize b hb : Result Std.Usize) = ok (num .Usize (a*b) (below_two h)) ∧
    Std.Usize.wrapping_mul (num .Usize a ha) (num .Usize b hb) = num .Usize (a*b) (below_two h) := by
  obtain ⟨m, run, wrapped, is⟩ := Straight.timesSize (num .Usize a ha) (num .Usize b hb) (by
    rw [UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq]; exact fits h)
  have : m = num .Usize (a*b) (below_two h) := UScalar.eq_of_val_eq (by rw [is, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq])
  exact ⟨run.trans (congrArg ok this), wrapped.trans this⟩
theorem size_times {a b : Nat} {ha hb} (h : a*b ≤ 4294967295) : (num .Usize a ha * num .Usize b hb : Result Std.Usize) = ok (num .Usize (a*b) (below_two h)) := (product h).1
theorem wrapping_times {a b : Nat} {ha hb} (h : a*b ≤ 4294967295) : UScalar.wrapping_mul (num .Usize a ha) (num .Usize b hb) = num .Usize (a*b) (below_two h) :=
  (product h).2
theorem more {a b : Nat} {ha hb} (h : a+b ≤ 4294967295) : UScalar.saturating_add (num .Usize a ha) (num .Usize b hb) = num .Usize (a+b) (below_two h) := capped _

end RunForward
