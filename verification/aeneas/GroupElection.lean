import Straight
import ComdatElection

/-! The two words of the shared COMDAT table. The first is immutable after
installation. Every successful update to the second installs a nonzero
rank and either claims an empty entry or displaces a later occurrence.
Ranks are group ordinals plus one. -/

open Aeneas Aeneas.Std Result bald_comdat_election
namespace GroupElection

private def tag (h : BitVec 64) (n : BitVec 32) (s : BitVec 8) : BitVec 32 :=
  (n <<< 5) ||| (s.setWidth 32 <<< 1) ||| (h.setWidth 32 &&& 1)

private theorem enc (h : Std.U64) (n : Std.U32) (s : Std.U8) (r : Std.U32) :
    encode h n s r = ok (h ||| 1#u64, ⟨r.bv ++ tag h.bv n.bv s.bv⟩) := by
  have join (a b : BitVec 32) : a ++ b = (a.setWidth 64 <<< 32) ||| b.setWidth 64 := by
    simpa only [show 32 + 32 = 64 by rfl, BitVec.setWidth_eq] using
      (BitVec.setWidth_append_eq_shiftLeft_setWidth_or (b := a) (b' := b) (w'' := 64))
  rw [join]
  straight [encode]

private theorem low (h : BitVec 64) (n : BitVec 32) (s : BitVec 8)
    (a : n.toNat < 2 ^ 27) (b : s.toNat < 16) :
    (tag h n s).toNat = n.toNat * 32 + s.toNat * 2 + h.toNat % 2 := by
  simp only [tag, BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
  have e : (1 : BitVec 32).toNat = 1 := rfl
  rw [e, Nat.and_one_is_mod, Nat.mod_eq_of_lt (show s.toNat < 2^32 by omega)]
  have left : n.toNat <<< 5 < 2^32 := by rw [Nat.shiftLeft_eq]; omega
  have right : s.toNat <<< 1 < 2^5 := by rw [Nat.shiftLeft_eq]; omega
  rw [Nat.mod_eq_of_lt left, Nat.mod_eq_of_lt (show s.toNat <<< 1 < 2^32 by omega),
      Nat.or_assoc]
  have odd : h.toNat % 2^32 % 2 < 2^1 := by omega
  rw [← Nat.shiftLeft_add_eq_or_of_lt odd,
    ← Nat.shiftLeft_add_eq_or_of_lt (show s.toNat <<< 1 + h.toNat % 2^32 % 2 < 2^5 by rw [Nat.shiftLeft_eq]; omega)]
  simp only [Nat.shiftLeft_eq]
  omega

private theorem eq_hash (x y : BitVec 64) (same : x ||| 1 = y ||| 1)
    (lo : x.toNat % 2 = y.toNat % 2) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i with
  | zero =>
    have bits : x &&& 1 = y &&& 1 := by
      apply BitVec.eq_of_toNat_eq
      simpa only [BitVec.toNat_and, show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod] using lo
    simpa using congrArg (fun w : BitVec 64 => w.getLsbD 0) bits
  | succ k =>
    simpa [hi] using congrArg (fun w : BitVec 64 => w.getLsbD (k+1)) same

private theorem unpack (r t : BitVec 32) :
    (r ++ t).setWidth 32 = t := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_append_eq_mul_add]
  have := t.isLt
  omega

/-- A matching slot identifies exactly the key used by the shard walk,
even for two hashes that differ only in the vacancy bit. -/
theorem signature (h h' k u v : Std.U64) (n n' r r' : Std.U32) (s s' : Std.U8)
    (a : n.val < 2 ^ 27) (b : n'.val < 2 ^ 27) (c : s.val < 16) (d : s'.val < 16)
    (first : encode h n s r = ok (k, u)) (second : encode h' n' s' r' = ok (k, v))
    (same : UScalar.cast .U32 u = UScalar.cast .U32 v) :
    h = h' ∧ n = n' ∧ s = s' := by
  rw [enc, ok.injEq, Prod.mk.injEq] at first second
  obtain ⟨kh, rfl⟩ := first
  obtain ⟨kh', rfl⟩ := second
  rw [UScalar.eq_equiv_bv_eq] at same
  change (r.bv ++ tag h.bv n.bv s.bv).setWidth 32 = (r'.bv ++ tag h'.bv n'.bv s'.bv).setWidth 32 at same
  rw [unpack, unpack] at same
  have eq := congrArg BitVec.toNat same
  rw [low _ _ _ a c, low _ _ _ b d] at eq
  have key : h.bv ||| (1 : BitVec 64) = h'.bv ||| (1 : BitVec 64) := by
    exact (UScalar.eq_equiv_bv_eq _ _).mp (kh.trans kh'.symm)
  change n.val * 32 + s.val * 2 + h.val % 2 = n'.val * 32 + s'.val * 2 + h'.val % 2 at eq
  refine ⟨(UScalar.eq_equiv_bv_eq _ _).mpr (eq_hash _ _ key ?_), UScalar.eq_of_val_eq ?_, UScalar.eq_of_val_eq ?_⟩
  · change h.val % 2 = h'.val % 2
    omega
  · omega
  · omega

/-- For an occupied slot with the same signature, a greater rank loses.
An earlier arrival that loses the compare-exchange retries against the
newly observed word. -/
theorem earliest (h k u v : Std.U64) (n r r' : Std.U32) (s : Std.U8)
    (live : 0 < r.val) (first : encode h n s r = ok (k, u))
    (second : encode h n s r' = ok (k, v)) :
    action u v = ok (if r.val < r'.val then Action.Lost else Action.Claim) := by
  rw [enc, ok.injEq, Prod.mk.injEq] at first second
  let t := tag h.bv n.bv s.bv
  have uv : u.val = r.val * 2^32 + t.toNat := by rw [← first.2]; exact BitVec.toNat_append_eq_mul_add _ _
  have vv : v.val = r'.val * 2^32 + t.toNat := by rw [← second.2]; exact BitVec.toNat_append_eq_mul_add _ _
  have nz : u ≠ 0#u64 := by
    intro z
    rw [z, show (0#u64 : Std.U64).val = 0 by rfl] at uv
    omega
  have same : UScalar.cast .U32 u = UScalar.cast .U32 v := by
    rw [← first.2, ← second.2, UScalar.eq_equiv_bv_eq]
    exact (unpack r.bv t).trans (unpack r'.bv t).symm
  have earlier : u < v ↔ r.val < r'.val := by rw [UScalar.lt_equiv]; omega
  simp [action, nz, same, earlier, lift, bind_ok]
  split <;> rfl

theorem replaced (h k u : Std.U64) (n r : Std.U32) (s : Std.U8)
    (live : 0 < r.val) (first : encode h n s r = ok (k, u)) :
    ∃ i, displaced u = ok i ∧ i.val + 1 = r.val := by
  rw [enc, ok.injEq, Prod.mk.injEq] at first
  let t := tag h.bv n.bv s.bv
  have high : (u.bv >>> 32).toNat = r.val := by
    rw [← first.2, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change (r.bv ++ t).toNat / 2^32 = r.bv.toNat
    rw [BitVec.toNat_append_eq_mul_add]
    have := t.isLt
    omega
  let x := UScalar.cast .Usize (⟨u.bv >>> 32⟩ : Std.U64)
  have size : x.val = r.val := by
    change ((u.bv >>> 32).setWidth System.Platform.numBits).toNat = _
    rw [BitVec.toNat_setWidth, high]
    have rank : r.val < 2^32 := r.bv.isLt
    have := System.Platform.numBits_eq
    rcases this with z|z <;> rw [z] <;> omega
  obtain ⟨i, run, wraps, diff⟩ := Straight.minusSize x 1#usize (by rw [size]; exact live)
  refine ⟨i, ?_, ?_⟩
  · straight [displaced]
    have eq := congrArg ok wraps
    assumption
  · have one : (1#usize : Std.Usize).val = 1 := rfl
    omega

/-- The third occurrence holds the entry until the first claims it.
The displaced occurrence has zero-based index two. -/
theorem example_claim :
    action 12884902184#u64 4294967592#u64 = ok Action.Claim ∧
    ∃ i, displaced 12884902184#u64 = ok i ∧ i.val + 1 = 3 := by
  have third : encode 8#u64 9#u32 4#u8 3#u32 = ok (9#u64,12884902184#u64) := by rw [enc]; rfl
  have first : encode 8#u64 9#u32 4#u8 1#u32 = ok (9#u64,4294967592#u64) := by rw [enc]; rfl
  have eq := signature _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
    third first (by rfl)
  obtain ⟨_,_,_⟩ := eq
  exact ⟨earliest _ _ _ _ _ _ _ _ (by decide) third first, replaced _ _ _ _ _ _ (by decide) third⟩

#print axioms example_claim
#print axioms signature
#print axioms earliest
#print axioms replaced
end GroupElection
