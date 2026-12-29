import WasmLinkWritten
import WasmLinkTablesItems

/-! The claim reads constants with a reader of its own. What the codec of constant expressions writes means the same there. -/
namespace WasmLink.Meaning
open CoreLink Tables

theorem sleb_put (k : Nat) : ∀ (v : Int) (rest : Bytes), 0 < k → -(2:Int)^(7*k-1) ≤ v → v < (2:Int)^(7*k-1) →
    sleb k ((putSigned v).toList ++ rest) = some (v, rest) := by
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro v rest _ lo hi
    have digit (d : Nat) (h : d < 256) : (UInt8.ofNat d).toNat = d := by simp; omega
    have list (c : UInt8) : (single c).toList = [c] := by
      rw [toList_data]; simp [single]
    rw [putSigned]
    split
    · rename_i small
      rw [list, List.singleton_append, sleb, digit _ (by omega)]
      split
      · congr 2; omega
      · split
        · congr 2; omega
        · omega
    · rename_i big
      have k0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · simp at lo hi; omega
        · exact h
      have pow : (2:Int)^(7*(k+1)-1) = 2^(7*k-1)*128 := by
        rw [show 7*(k+1)-1 = 7*k-1+7 by omega, Int.pow_add]; rfl
      rw [pow] at lo hi
      have rest_ : (single (.ofNat ((v%128).toNat+128)) ++ putSigned (v/128)).toList ++ rest
          = .ofNat ((v%128).toNat+128) :: ((putSigned (v/128)).toList ++ rest) := by
        simp only [toList_data, single]; simp
      rw [rest_, sleb, digit _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ih _ rest k0 (by omega) (by omega)]
      have sum : (((v%128).toNat+128 : Nat) : Int)-128+128*(v/128) = v := by omega
      exact congrArg (fun n => some (n, rest)) sum

/-- The value of an address in a constant of 32 or 64 bits. -/
theorem constant_i32 (n : Nat) : constant? (expression [.i32 (BitVec.ofNat 32 n).toInt]) = some (n%2^32) := by
  have e : expression [.i32 (BitVec.ofNat 32 n).toInt] = single 0x41 ++ (putSigned (BitVec.ofNat 32 n).toInt ++ single 0x0b) := by
    simp [expression, constants]
    rfl
  have lo := BitVec.le_toInt (BitVec.ofNat 32 n)
  have hi := BitVec.toInt_lt (x := BitVec.ofNat 32 n)
  have back := sleb_put 5 (BitVec.ofNat 32 n).toInt [0x0b] (by decide)
    (by simp at lo ⊢; omega) (by simp at hi ⊢; omega)
  have list : (expression [.i32 (BitVec.ofNat 32 n).toInt]).toList = 0x41 :: ((putSigned (BitVec.ofNat 32 n).toInt).toList ++ [0x0b]) := by
    rw [e]; simp only [toList_data, single]; simp
  have value : ((BitVec.ofNat 32 n).toInt%2^32).toNat = n%2^32 := by
    rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat]
    simp only [Int.bmod_def]
    split <;> omega
  unfold constant?
  rw [list]
  simp only [Format.read, back, Option.bind_some]
  rw [ite_eq_left ⟨by simpa using lo, by simpa using hi⟩]
  exact congrArg some value

theorem constant_i64 (n : Nat) : constant? (expression [.i64 (BitVec.ofNat 64 n).toInt]) = some (n%2^64) := by
  have e : expression [.i64 (BitVec.ofNat 64 n).toInt] = single 0x42 ++ (putSigned (BitVec.ofNat 64 n).toInt ++ single 0x0b) := by
    simp [expression, constants]
    rfl
  have lo := BitVec.le_toInt (BitVec.ofNat 64 n)
  have hi := BitVec.toInt_lt (x := BitVec.ofNat 64 n)
  have back := sleb_put 10 (BitVec.ofNat 64 n).toInt [0x0b] (by decide)
    (by simp at lo ⊢; omega) (by simp at hi ⊢; omega)
  have list : (expression [.i64 (BitVec.ofNat 64 n).toInt]).toList = 0x42 :: ((putSigned (BitVec.ofNat 64 n).toInt).toList ++ [0x0b]) := by
    rw [e]; simp only [toList_data, single]; simp
  have value : ((BitVec.ofNat 64 n).toInt%2^64).toNat = n%2^64 := by
    rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat]
    simp only [Int.bmod_def]
    split <;> omega
  unfold constant?
  rw [list]
  simp only [Format.read, back, Option.bind_some]
  rw [ite_eq_left ⟨by simpa using lo, by simpa using hi⟩]
  exact congrArg some value

end WasmLink.Meaning
