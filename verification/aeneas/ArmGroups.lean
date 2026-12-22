import Straight
import ElfArmPc

/-! The groups of an ARM group relocation, for any magnitude. -/
open Aeneas Aeneas.Std Result bald_elf_arm_pc
namespace ArmGroups
-- The two overflow modes take different branches of `first`.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The leading zeros of `v`, rounded down to a rotation the immediate has. -/
def skipped (v : BitVec 32) : Nat := v.leadingZeros / 2 * 2
/-- What remains of `v` without its top eight significant bits. -/
def rest (v : BitVec 32) : BitVec 32 := v &&& (0x00ffffff#32 >>> skipped v)
def residual : Nat → BitVec 32 → BitVec 32
  | 0, v => v
  | n + 1, v => residual n (rest v)

theorem zeros_le (v : BitVec 32) : v.leadingZeros ≤ 32 := by
  unfold BitVec.leadingZeros
  split <;> omega

theorem top (v : BitVec 32) (h : v ≠ 0) :
    v.toNat < 2^(32 - v.leadingZeros) ∧ 2^(31 - v.leadingZeros) ≤ v.toNat ∧ v.leadingZeros < 32 := by
  have nz : v.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
  have a := Nat.pow_log_le_self 2 nz
  have b := Nat.lt_pow_succ_log_self (b := 2) (by omega) v.toNat
  have c : Nat.log 2 v.toNat < 32 := Nat.log_lt_of_lt_pow nz v.isLt
  rw [BitVec.leadingZeros,ite_eq_right h]
  refine ⟨?_,?_,by omega⟩
  · rwa [show 32 - (32 - Nat.log 2 v.toNat - 1) = Nat.log 2 v.toNat + 1 by omega]
  · rwa [show 31 - (32 - Nat.log 2 v.toNat - 1) = Nat.log 2 v.toNat by omega]

theorem skip (v : Std.U32) : (core.num.U32.leading_zeros v &&& ~~~1#u32).val = skipped v.bv := by
  have small := zeros_le v.bv
  unfold skipped core.num.U32.leading_zeros
  generalize v.bv.leadingZeros = n at *
  change (BitVec.ofNat 32 n &&& ~~~1#32).toNat = _
  interval_cases n <;> rfl

private theorem below (k i : Nat) : (0x00ffffff#32 >>> k).getLsbD i = decide (i + k < 24) := by
  rw [BitVec.getLsbD_ushiftRight,BitVec.getLsbD,show (0x00ffffff#32).toNat = 2^24-1 by rfl,
    Nat.testBit_two_pow_sub_one,Nat.add_comm]

private theorem clear (v : BitVec 32) (h : v ≠ 0) (i : Nat) (hi : 32 - v.leadingZeros ≤ i) : v.getLsbD i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (top v h).1 (Nat.pow_le_pow_right (by omega) hi))

/-- A group is one byte at an even position, and holds the leading bit. -/
theorem group (v : BitVec 32) : v ^^^ rest v = v &&& (255#32 <<< (24 - skipped v)) := by
  by_cases h : v = 0
  · subst h
    simp [rest]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have window : (255#32 <<< (24 - skipped v)).getLsbD i =
      (decide (24 - skipped v ≤ i) && decide (i < 32 - skipped v ∨ i < 8)) := by
    rw [BitVec.getLsbD_shiftLeft,BitVec.getLsbD,show (255#32).toNat = 2^8-1 by rfl,Nat.testBit_two_pow_sub_one]
    simp only [hi,decide_true,Bool.true_and]
    by_cases c : i < 24 - skipped v
    · simp [c,show ¬ 24 ≤ i + skipped v by omega]
    · have : i - (24 - skipped v) < 8 ↔ i < 32 - skipped v ∨ i < 8 := by omega
      simp [c,this,show 24 - skipped v ≤ i by omega]
  simp only [rest,BitVec.getLsbD_xor,BitVec.getLsbD_and,below,window]
  by_cases c : 32 ≤ i + skipped v
  · rw [clear v h i (by unfold skipped at c; omega)]
    simp
  · by_cases d : i + skipped v < 24
    · simp [d,show ¬ 24 ≤ i + skipped v by omega]
    · simp [d,show 24 ≤ i + skipped v by omega,show i < 32 - skipped v by omega]

private theorem shrink (v : BitVec 32) (n : Nat) (small : v.toNat < 2^(n+8)) (even : n % 2 = 0) :
    (rest v).toNat < 2^n := by
  by_cases h : v = 0
  · subst h
    simp [rest]
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  change (rest v).getLsbD i = false
  rw [rest,BitVec.getLsbD_and,below]
  have : 31 - v.leadingZeros < n + 8 :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (lt_of_le_of_lt (top v h).2.1 small)
  have : ¬ i + skipped v < 24 := by
    unfold skipped
    omega
  simp [this]

private theorem four (v : BitVec 32) : residual 4 v = 0 := by
  have a := shrink v 24 v.isLt rfl
  have b := shrink _ 16 a rfl
  have c := shrink _ 8 b rfl
  have d := shrink _ 0 c rfl
  apply BitVec.eq_of_toNat_eq
  exact Nat.lt_one_iff.mp d

private theorem residual_zero (n : Nat) : residual n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : rest 0 = 0 := by simp [rest]
    rw [residual,this,ih]

private theorem next (n : Nat) : ∀ v, residual (n + 1) v = rest (residual n v) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact fun v => ih (rest v)

private theorem stop (v g : Std.U32) (h : core.num.U32.leading_zeros v &&& ~~~1#u32 = 32#u32) :
    v.bv = 0 ∧ group_residual_loop.body v g = ok (.done v) := by
  constructor
  · by_contra nz
    have a := skip v
    rw [h] at a
    have b := (top v.bv nz).2.2
    change 32 = v.bv.leadingZeros / 2 * 2 at a
    omega
  · simp only [group_residual_loop.body,lift,bind_ok,h,ite_true]

private theorem turn (v g : Std.U32) (h : ¬ core.num.U32.leading_zeros v &&& ~~~1#u32 = 32#u32) :
    (g = 0#u32 → group_residual_loop.body v g = ok (.done v)) ∧
    ∀ n, g.val = n + 1 → ∃ g' : Std.U32, g'.val = n ∧
      group_residual_loop.body v g = ok (.cont (⟨rest v.bv⟩,g')) := by
  have small : (core.num.U32.leading_zeros v &&& ~~~1#u32).val < 32 := by
    have a := skip v
    have b := zeros_le v.bv
    have : (core.num.U32.leading_zeros v &&& ~~~1#u32).val ≠ 32 := fun e => h (by scalar_tac)
    unfold skipped at a
    omega
  constructor
  · intro zero
    simp only [group_residual_loop.body,lift,bind_ok,h,zero,ite_true,ite_false]
    try rw [Straight.shrBy _ _ small,bind_ok]
  · intro n hg
    obtain ⟨g',down,wrap,value⟩ := Straight.minus32 g 1#u32 (by scalar_tac)
    have nz : ¬ g = 0#u32 := by scalar_tac
    refine ⟨g',by scalar_tac,?_⟩
    simp only [group_residual_loop.body,lift,bind_ok,h,nz,ite_false]
    first
      | rw [Straight.shrBy _ _ small,bind_ok,down,bind_ok]
      | rw [Straight.shrU32By _ _ small,wrap]
    rw [rest,← skip v]
    rfl

private theorem run (n : Nat) : ∀ g v : Std.U32, g.val = n → group_residual g v = ok ⟨residual n v.bv⟩ := by
  induction n with
  | zero =>
    intro g v hg
    rw [group_residual,group_residual_loop,loop.eq_def]
    by_cases h : core.num.U32.leading_zeros v &&& ~~~1#u32 = 32#u32
    · simp only [(stop v g h).2,bind_ok]
      rfl
    · simp only [(turn v g h).1 (by scalar_tac),bind_ok]
      rfl
  | succ n ih =>
    intro g v hg
    rw [group_residual,group_residual_loop,loop.eq_def]
    by_cases h : core.num.U32.leading_zeros v &&& ~~~1#u32 = 32#u32
    · obtain ⟨zero,done⟩ := stop v g h
      simp only [done,bind_ok,zero,residual_zero]
      exact congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr zero)
    · obtain ⟨g',value,next⟩ := (turn v g h).2 n hg
      simp only [next,bind_ok]
      exact ih g' ⟨rest v.bv⟩ value

private theorem apart (v : BitVec 32) (n : Nat) : ∀ k, residual (n + k) v &&& residual n v = residual (n + k) v := by
  intro k
  induction k with
  | zero => exact BitVec.and_self
  | succ k ih =>
    rw [← Nat.add_assoc,next,rest,BitVec.and_assoc,BitVec.and_comm (_ >>> _),← BitVec.and_assoc,ih]

/-- For any magnitude, each group takes the byte at an even position that
holds the leading bit of what the earlier groups left. The parts are disjoint,
nothing remains after four groups, and together they are the magnitude. -/
theorem groups_partition (v : Std.U32) :
    (∀ g : Std.U32, group_residual g v = ok ⟨residual g.val v.bv⟩) ∧ residual 0 v.bv = v.bv ∧ residual 4 v.bv = 0 ∧
    (∀ n, residual n v.bv ^^^ residual (n + 1) v.bv =
      residual n v.bv &&& (255#32 <<< (24 - skipped (residual n v.bv)))) ∧
    (∀ i j, i < j → (residual i v.bv ^^^ residual (i + 1) v.bv) &&& (residual j v.bv ^^^ residual (j + 1) v.bv) = 0) ∧
    (residual 0 v.bv ^^^ residual 1 v.bv) ||| (residual 1 v.bv ^^^ residual 2 v.bv) |||
      (residual 2 v.bv ^^^ residual 3 v.bv) ||| (residual 3 v.bv ^^^ residual 4 v.bv) = v.bv := by
  refine ⟨fun g => run _ g v rfl,rfl,four v.bv,fun n => by rw [next]; exact group _,?_,?_⟩
  · intro i j h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt h
    have a := apart v.bv i (k + 1)
    have b := apart v.bv (i + 1) k
    have c := apart v.bv (i + k + 1) 1
    rw [show i + 1 + k = i + k + 1 by omega] at b
    rw [← Nat.add_assoc] at a
    apply BitVec.eq_of_getLsbD_eq
    intro x hx
    have a := congrArg (·.getLsbD x) a
    have b := congrArg (·.getLsbD x) b
    have c := congrArg (·.getLsbD x) c
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_xor] at *
    revert a b c
    cases (residual i v.bv).getLsbD x <;> cases (residual (i+1) v.bv).getLsbD x <;>
      cases (residual (i+k+1) v.bv).getLsbD x <;> cases (residual (i+k+1+1) v.bv).getLsbD x <;> simp
  · have a := apart v.bv 0 1
    have b := apart v.bv 1 1
    have c := apart v.bv 2 1
    rw [four]
    change _ = residual 0 v.bv
    apply BitVec.eq_of_getLsbD_eq
    intro x hx
    have a := congrArg (·.getLsbD x) a
    have b := congrArg (·.getLsbD x) b
    have c := congrArg (·.getLsbD x) c
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_or] at *
    revert a b c
    cases (residual 0 v.bv).getLsbD x <;> cases (residual 1 v.bv).getLsbD x <;>
      cases (residual 2 v.bv).getLsbD x <;> cases (residual 3 v.bv).getLsbD x <;> simp

#print axioms groups_partition

end ArmGroups
