import LebUnsigned

/-! The reader of two- and three-byte numbers. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_binary_read
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private theorem digit32 (b : Std.U8) : core.convert.num.FromU32U8.from (b &&& 127#u8) = ⟨BitVec.ofNat 32 (b.val % 128)⟩ := by
  have := low_bits b
  apply UScalar.eq_of_val_eq
  rw [core.convert.num.FromU32U8.from_val_eq,this]
  change _ = (BitVec.ofNat 32 _).toNat
  rw [BitVec.toNat_ofNat]
  omega

private theorem last32 (b : Std.U8) (small : b.val < 128) : core.convert.num.FromU32U8.from b = ⟨BitVec.ofNat 32 (b.val % 128)⟩ := by
  apply UScalar.eq_of_val_eq
  rw [core.convert.num.FromU32U8.from_val_eq]
  change _ = (BitVec.ofNat 32 _).toNat
  rw [BitVec.toNat_ofNat]
  omega

private theorem raised (d : Nat) (s : Std.I32) (n : Nat) (is : s.val = n) (small : n < 32) :
    (⟨BitVec.ofNat 32 d⟩ : Std.U32) <<< s = ok ⟨BitVec.ofNat 32 d <<< n⟩ ∧
    Std.U32.wrapping_shl ⟨BitVec.ofNat 32 d⟩ (IScalar.hcast .U32 s) = ⟨BitVec.ofNat 32 d <<< n⟩ := by
  have amount : s.toNat = n := by change s.val.toNat = _; omega
  have h : 0 ≤ s.val ∧ s.toNat < 32 := ⟨by omega,by omega⟩
  exact ⟨(Straight.shl _ _ (t := .U32) h).trans (by rw [amount]),(Straight.shlU32 _ _ h).trans (by rw [amount])⟩

private theorem index_at (s : Slice Std.U8) (i : Std.Usize) (h : i.val < s.val.length) : Slice.index_usize s i = ok s.val[i.val] := by
  obtain ⟨x,run,is⟩ := Straight.result (Slice.index_usize_spec s i h)
  rw [run,is]

private theorem as_number (l : Bytes) (k : Nat) (h : k < l.length) (small : k < 4) (o : Open l k) (e : l[k].val < 128) :
    decoded false l = (.number ((⟨BitVec.ofNat 32 (value (l.take (k + 1)))⟩ : Std.U32).val : Nat),k + 1) := by
  have low : value (l.take (k + 1)) < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (take_small l (k + 1)) (Nat.pow_le_pow_right (by decide) (by omega))
  have is : ((⟨BitVec.ofNat 32 (value (l.take (k + 1)))⟩ : Std.U32).val : Nat) = value (l.take (k + 1)) := by
    change (BitVec.ofNat 32 _).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt low]
  have n : number false (l.take (k + 1)) = value (l.take (k + 1)) := by simp [number]
  rw [decoded_end o h (by omega) e,n,ite_eq_left (by simp only [fits,Bool.false_eq_true,ite_false]; omega),is]

/-- The short reader takes numbers of two or three bytes, and leaves everything else to its caller's fallback. -/
theorem uleb128_2_or_3_agrees (bytes : Slice Std.U8) (p : Std.Usize) (h : p.val < bytes.val.length) (more : 128 ≤ bytes.val[p.val].val) :
    ∃ o, leb128.uleb128_2_or_3 bytes p = ok o ∧
      match o with
      | some (v,n) => decoded false (bytes.val.drop p.val) = (.number v.val,n.val) ∧ n.val ≤ 3
      | none => ∀ v n, decoded false (bytes.val.drop p.val) = (.number v,n) → 3 < n := by
  obtain ⟨s,is⟩ : ∃ s : Slice Std.U8, s = bytes.drop p := ⟨_,rfl⟩
  have list : s.val = bytes.val.drop p.val := by rw [is]; simp
  have len : s.val.length = bytes.val.length - p.val := by rw [list]; simp
  have get : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes { start := p } = ok (some s) := by
    have : p.val ≤ bytes.val.length := by omega
    simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,this,is]
  have more : 128 ≤ (s.val[0]'(by omega)).val := by simpa [list] using more
  have size : (Slice.len s).val = s.val.length := by simp
  have start : Open s.val 1 := by
    refine ⟨by omega,fun i _ small => ?_⟩
    obtain rfl : i = 0 := by omega
    exact more
  rw [← list]
  unfold leb128.uleb128_2_or_3
  have go : ∀ o, (if (Slice.len s) < 2#usize then ok none else _ : Result (Option (Std.U32 × Std.Usize))) = ok o →
      leb128.uleb128_2_or_3 bytes p = ok o := fun o run =>
    (Straight.pass get _).trans ((Straight.pass rfl _).trans run)
  by_cases two : s.val.length < 2
  · refine ⟨none,go _ (ite_eq_left (by change (Slice.len s).val < 2; omega)),fun v n d => ?_⟩
    have := decoded_after start (by omega) d
    omega
  have first := index_at s 0#usize (by change 0 < _; omega)
  have second := index_at s 1#usize (by change 1 < _; omega)
  have low := digit32 (s.val[0]'(by omega))
  have at1 := raised ((s.val[1]'(by omega)).val % 128) 7#i32 7 rfl (by decide)
  have v2 : BitVec.ofNat 32 ((s.val[0]'(by omega)).val % 128) ||| (BitVec.ofNat 32 ((s.val[1]'(by omega)).val % 128) <<< 7) =
      BitVec.ofNat 32 (value (s.val.take 2)) := by
    rw [join _ _ _ (by omega),value_take _ 1 (by omega),value_take _ 0 (by omega)]; simp [value]
  have head : ¬ Slice.len s < 2#usize := by change ¬ (Slice.len s).val < 2; omega
  have or (x y : BitVec 32) : ((⟨x⟩ : Std.U32) ||| ⟨y⟩) = ⟨x ||| y⟩ := rfl
  by_cases e : (s.val[1]'(by omega)).val < 128
  · refine ⟨some (⟨BitVec.ofNat 32 (value (s.val.take 2))⟩,2#usize),go _ ?_,as_number s.val 1 (by omega) (by omega) start e,by decide⟩
    refine (ite_eq_right head).trans ?_
    refine (Straight.pass first _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass second _).trans ?_)))
    refine (ite_eq_left (show (s.val[1]'(by omega)) < 128#u8 from e)).trans ?_
    refine (Straight.pass (congrArg ok (last32 _ e)) _).trans ?_
    first
      | refine (Straight.pass at1.1 _).trans ?_
      | refine (Straight.pass (congrArg ok at1.2) _).trans ?_
    refine (Straight.pass (congrArg ok ((congrArg (· ||| _) low).trans ((or _ _).trans (congrArg _ v2)))) _).trans ?_
    rfl
  have long : Open s.val 2 := start.next (by omega) (by omega)
  have past : ¬ (s.val[1]'(by omega)) < 128#u8 := e
  by_cases more : s.val.length < 3
  · refine ⟨none,go _ ?_,fun v n d => ?_⟩
    · refine (ite_eq_right head).trans ?_
      refine (Straight.pass first _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass second _).trans ?_)))
      refine (ite_eq_right past).trans ?_
      exact ite_eq_right (by change ¬ 3 ≤ (Slice.len s).val; omega)
    · have := decoded_after long (by omega) d
      omega
  have third := index_at s 2#usize (by change 2 < _; omega)
  have enough : Slice.len s ≥ 3#usize := by change 3 ≤ (Slice.len s).val; omega
  by_cases f : (s.val[2]'(by omega)).val < 128
  · have at2 := raised ((s.val[2]'(by omega)).val % 128) 14#i32 14 rfl (by decide)
    have small := take_small s.val 2
    have v3 : BitVec.ofNat 32 (value (s.val.take 2)) ||| (BitVec.ofNat 32 ((s.val[2]'(by omega)).val % 128) <<< 14) =
        BitVec.ofNat 32 (value (s.val.take 3)) := by
      rw [join _ _ _ small,value_take _ 2 (by omega),show (128 : Nat) ^ 2 = 2 ^ (7 * 2) from rfl]
    refine ⟨some (⟨BitVec.ofNat 32 (value (s.val.take 3))⟩,3#usize),go _ ?_,as_number s.val 2 (by omega) (by omega) long f,by decide⟩
    refine (ite_eq_right head).trans ?_
    refine (Straight.pass first _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass second _).trans ?_)))
    refine (ite_eq_right past).trans ((ite_eq_left enough).trans ((Straight.pass third _).trans ?_))
    refine (ite_eq_left (show (s.val[2]'(by omega)) < 128#u8 from f)).trans ?_
    refine (Straight.pass rfl _).trans ((Straight.pass (congrArg ok (digit32 _)) _).trans ?_)
    first
      | refine (Straight.pass at1.1 _).trans ?_
      | refine (Straight.pass (congrArg ok at1.2) _).trans ?_
    refine (Straight.pass (congrArg ok ((congrArg (· ||| _) low).trans ((or _ _).trans (congrArg _ v2)))) _).trans ?_
    refine (Straight.pass (congrArg ok (last32 _ f)) _).trans ?_
    first
      | refine (Straight.pass at2.1 _).trans ?_
      | refine (Straight.pass (congrArg ok at2.2) _).trans ?_
    refine (Straight.pass (congrArg ok ((or _ _).trans (congrArg _ v3))) _).trans ?_
    rfl
  · refine ⟨none,go _ ?_,fun v n d => (decoded_after (long.next (by omega) (by omega)) (by omega) d).1⟩
    refine (ite_eq_right head).trans ?_
    refine (Straight.pass first _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass second _).trans ?_)))
    refine (ite_eq_right past).trans ((ite_eq_left enough).trans ((Straight.pass third _).trans ?_))
    exact ite_eq_right (show ¬ (s.val[2]'(by omega)) < 128#u8 from f)

/-- 300 in two bytes, which another byte follows. -/
def three_hundred : Slice Std.U8 := .from [0xac#u8,2#u8,0x80#u8] (by simp; scalar_tac)

theorem three_hundred_read : ∃ v n, leb128.uleb128_2_or_3 three_hundred 0#usize = ok (some (v,n)) ∧ v.val = 300 ∧ n.val = 2 := by
  have is : three_hundred.val = [0xac#u8,2#u8,0x80#u8] := Slice.from_val ..
  obtain ⟨o,run,found⟩ := uleb128_2_or_3_agrees three_hundred 0#usize (by simp [is]) (by simp [is])
  have read : decoded false (three_hundred.val.drop (0#usize : Std.Usize).val) = (.number 300,2) := by rw [is]; rfl
  rw [read] at found
  cases o with
  | none => exact absurd (found 300 2 rfl) (by decide)
  | some x =>
    obtain ⟨v,n⟩ := x
    simp only [Prod.mk.injEq,Outcome.number.injEq] at found
    exact ⟨v,n,run,by omega,found.1.2.symm⟩

#print axioms uleb128_2_or_3_agrees
#print axioms three_hundred_read
end bald_binary_read
