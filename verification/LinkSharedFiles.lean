import LinkShared
import LinkEvaluate

/-! The command `ld -static -o out a.o b.o` for the two objects of `LinkShared`. -/
namespace LinkShared.Run
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
set_option exponentiation.threshold 10000

def files : CoreLink.Files where
  read p := if p = "a.o" then some first else if p = "b.o" then some second else none
def args : List String := ["-static","-o","out","a.o","b.o"]

theorem literal {b real : ByteArray} {n whole : Nat} (e : b = real) (size : b.size = n) (small : whole < 2^(8*n))
    (table : ((List.range n).all fun p => bytes real p == whole >>> (8*p) % 256) = true) (p : Nat) : bytes b p = whole >>> (8*p) % 256 := by
  by_cases h : p < n
  · rw [e]; simpa using List.all_eq_true.mp table p (List.mem_range.mpr h)
  · have z : whole >>> (8*p) = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega)))
    have n : b.size ≤ p := by omega
    rw [z]; simp [bytes,Nat.not_lt.mpr n]

-- Check each literal with one traversal of the actual bytes. The digit
-- lemma gives the same pointwise table without indexing a long list anew
-- for each offset.
private def digits (xs : List UInt8) := xs.foldr (fun c n => c.toNat + 256*n) 0

private theorem digit (xs : List UInt8) (i : Nat) :
    (xs[i]?.getD 0).toNat = digits xs >>> (8*i) % 256 := by
  induction xs generalizing i with
  | nil => simp [digits]
  | cons x xs ih =>
    have eq : digits (x::xs) = x.toNat + 256 * digits xs := rfl
    rw [eq]
    cases i with
    | zero => simp [Nat.mod_eq_of_lt x.toNat_lt]
    | succ i =>
      rw [Nat.mul_succ,Nat.add_comm (8*i),Nat.shiftRight_add,
        Nat.shiftRight_eq_div_pow _ 8,show 2^8 = 256 from rfl,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt x.toNat_lt,Nat.zero_add]
      exact ih i

private theorem byte_table {b : ByteArray} {n whole : Nat}
    (packed : digits b.data.toList = whole) :
    ((List.range n).all fun p => bytes b p == whole >>> (8*p) % 256) = true := by
  refine List.all_eq_true.mpr fun p _ => ?_
  rw [← packed,← digit,Array.getElem?_toList,beq_iff_eq]
  unfold bytes
  split
  · rename_i h
    rw [Array.getElem?_eq_getElem (show p < b.data.size from h)]; rfl
  · rename_i h
    rw [Array.getElem?_eq_none (show b.data.size ≤ p from Nat.le_of_not_lt h)]; rfl

opaque onePack : {b : ByteArray // b = first} := ⟨first,rfl⟩
def one : ByteArray := onePack.1
theorem one_is : one = first := onePack.2
theorem one_size : one.size = 568 := by rw [one_is]; decide +kernel
abbrev oneNumber : Nat := 0x6261747274732e006261746d79732e007373622e00617461642e00747865742e00630074726174735f0005c300000000000000080000000000000008fff2001100000008000000000000000000000000000000000001001000000001000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000002b000000000000020a000000000000000000000000000000000000000300000023000000000000001800000000000000080000000100000005000000000000004800000000000001c000000000000000000000000000000000000000020000001b0000000000000000000000000000000100000000000000000000000000000001000000000000020a000000000000000000000000000000030000000800000016000000000000000000000000000000010000000000000000000000000000000100000000000002090000000000000000000000000000000300000001000000100000000000000000000000000000000100000000000000000000000000000001000000000000020800000000000000000000000000000006000000010000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000600400000000000400000000000000000000000400000000000000000000000000000000000000001003e0001000000000000000000010102464c457f
theorem one_bytes (p : Nat) : bytes one p = oneNumber >>> (8*p) % 256 :=
  literal one_is one_size (by decide +kernel) (byte_table (by decide +kernel)) p
attribute [cbv_opaque] one
attribute [cbv_eval] one_size one_bytes
opaque twoPack : {b : ByteArray // b = second} := ⟨second,rfl⟩
def two : ByteArray := twoPack.1
theorem two_is : two = second := twoPack.2
theorem two_size : two.size = 536 := by rw [two_is]; decide +kernel
abbrev twoNumber : Nat := 0x6261747274732e006261746d79732e007373622e00617461642e00747865742e00660006c3000000000000000000000000000000000001001000000001000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000002400000000000001f200000000000000000000000000000000000000030000001c000000000000001800000000000000080000000100000005000000000000003000000000000001c0000000000000000000000000000000000000000200000014000000000000000000000000000000010000000000000000000000000000000000000000000001f200000000000000000000000000000003000000080000000f000000000000000000000000000000010000000000000000000000000000000100000000000001f1000000000000000000000000000000030000000100000009000000000000000000000000000000010000000000000000000000000000000100000000000001f0000000000000000000000000000000060000000100000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000600400000000000400000000000000000000000400000000000000000000000000000000000000001003e0001000000000000000000010102464c457f
theorem two_bytes (p : Nat) : bytes two p = twoNumber >>> (8*p) % 256 :=
  literal two_is two_size (by decide +kernel) (byte_table (by decide +kernel)) p
attribute [cbv_opaque] two
attribute [cbv_eval] two_size two_bytes

end LinkShared.Run
