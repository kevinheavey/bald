import CoffDigits

/-! Bald finds the end of a name of eight bytes with arithmetic on the whole word: subtracting one from each byte borrows only
at and after the first zero. -/
open Aeneas Aeneas.Std Result bald_coff
open Stub (unsigned)
namespace CoffInline
set_option linter.unusedSimpArgs false

def ones : Nat → Nat
  | 0 => 0
  | n+1 => 1+256*ones n

theorem ones_lt (n : Nat) : ones n < 256^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [ones,Nat.pow_succ]; omega

theorem unsigned_lt (l : List Std.U8) : unsigned l < 256^l.length := by
  induction l with
  | nil => decide
  | cons b l ih => rw [unsigned,List.length_cons,Nat.pow_succ]; have : b.val < 256 := b.bv.isLt; omega

theorem and_split (a b x y : Nat) (ha : a < 256) (hb : b < 256) : (a+256*x) &&& (b+256*y) = (a &&& b)+256*(x &&& y) := by
  have low : (a+256*x) &&& (b+256*y) = 256*(((a+256*x) &&& (b+256*y))/256)+((a+256*x) &&& (b+256*y))%256 := (Nat.div_add_mod _ _).symm
  rw [low]
  have h1 : ((a+256*x) &&& (b+256*y))/256 = x &&& y := by
    rw [show 256 = 2^8 from rfl,Nat.and_div_two_pow]
    congr 1 <;> omega
  have h2 : ((a+256*x) &&& (b+256*y))%256 = a &&& b := by
    rw [show 256 = 2^8 from rfl,Nat.and_mod_two_pow]
    congr 1 <;> omega
  rw [h1,h2]; omega

/-- The word that has a bit for each zero byte, up to the first. -/
def mark (l : List Std.U8) : Nat :=
  ((unsigned l+256^l.length-ones l.length)%256^l.length &&& (256^l.length-1-unsigned l)) &&& 128*ones l.length

private theorem mod_step (a q p : Nat) (ha : a < 256) (hp : 0 < p) : (a+256*q)%(p*256) = a+256*(q%p) := by
  have whole : a+256*q = (a+256*(q%p))+p*256*(q/p) := by
    have := Nat.div_add_mod q p
    calc a+256*q = a+256*(p*(q/p)+q%p) := by rw [this]
      _ = _ := by ring
  rw [whole,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by have := Nat.mod_lt q hp; omega)

theorem mark_cons (b : Std.U8) (l : List Std.U8) :
    if b.val = 0 then ∃ y, mark (b :: l) = 128+256*y else mark (b :: l) = 256*mark l := by
  have o := ones_lt l.length
  have u := unsigned_lt l
  have byte : b.val < 256 := b.bv.isLt
  have flip : l.length.succ = l.length+1 := rfl
  unfold mark
  simp only [List.length_cons,unsigned,ones,Nat.pow_succ]
  generalize 256^l.length = p at o u
  generalize ones l.length = c at o
  generalize unsigned l = v at u
  have rest : p*256-1-(b.val+256*v) = (255-b.val)+256*(p-1-v) := by omega
  have top : 128*(1+256*c) = 128+256*(128*c) := by ring
  by_cases z : b.val = 0
  · rw [ite_eq_left z,rest,top,z]
    have : 0+256*v+p*256-(1+256*c) = 255+256*(v+p-c-1) := by omega
    rw [this,mod_step _ _ _ (by decide) (by omega),and_split _ _ _ _ (by decide) (by decide),and_split _ _ _ _ (by decide) (by decide)]
    exact ⟨_,rfl⟩
  · rw [ite_eq_right z,rest,top]
    have : b.val+256*v+p*256-(1+256*c) = (b.val-1)+256*(v+p-c) := by omega
    rw [this,mod_step _ _ _ (by omega) (by omega),and_split _ _ _ _ (by omega) (by omega),and_split _ _ _ _ (by exact Nat.lt_of_le_of_lt Nat.and_le_left (by omega)) (by decide)]
    have none_ : ∀ k < 256, k ≠ 0 → ((k-1) &&& (255-k)) &&& 128 = 0 := by decide +kernel
    rw [none_ _ byte z,Nat.zero_add]

/-- The lowest bit is the highest of the first zero byte. -/
theorem mark_first (l : List Std.U8) : let j := l.findIdx (· == 0#u8)
    if j < l.length then ∃ y, mark l = 256^j*(128+256*y) else mark l = 0 := by
  induction l with
  | nil => simp [mark,ones]
  | cons b l ih =>
    have := mark_cons b l
    dsimp only at ih ⊢
    rw [List.findIdx_cons]
    by_cases z : b.val = 0
    · have : b = 0#u8 := UScalar.eq_of_val_eq z
      subst this
      simpa using mark_cons 0#u8 l
    · have no : (b == 0#u8) = false := by rw [beq_eq_false_iff_ne]; intro e; apply z; rw [e]; rfl
      rw [ite_eq_right z] at this
      rw [no,List.length_cons]
      simp only [Bool.false_eq_true,ite_false]
      by_cases lt : l.findIdx (· == 0#u8) < l.length
      · rw [ite_eq_left lt] at ih
        obtain ⟨y,ih⟩ := ih
        rw [ite_eq_left (by omega)]
        exact ⟨y,by rw [this,ih,Nat.pow_succ]; ring⟩
      · rw [ite_eq_right lt] at ih
        rw [ite_eq_right (by omega),this,ih]

theorem trailing (x : Std.U64) (j y : Nat) (is : x.val = 256^j*(128+256*y)) : (core.num.U64.trailing_zeros x).val = 8*j+7 := by
  have power : x.val = 2^(8*j+7)*(1+2*y) := by
    rw [is,show 256 = 2^8 from rfl,← Nat.pow_mul,Nat.pow_add]; ring
  have bit (k : Nat) : x.bv.getLsbD k = (decide (k ≥ 8*j+7) && (1+2*y).testBit (k-(8*j+7))) := by
    change x.val.testBit k = _
    rw [power,Nat.testBit_two_pow_mul]
  have here : x.bv.getLsbD (8*j+7) = true := by rw [bit]; simp [Nat.testBit_zero]
  have w : x.bv ≠ 0#64 := by intro e; rw [e] at here; simp at here
  have size : x.bv.ctz.toNat < 2^32 := by
    have := BitVec.lt_def.mp (BitVec.ctz_lt_iff_ne_zero.mpr w)
    change _ < 64 at this
    omega
  have value : (core.num.U64.trailing_zeros x).val = x.bv.ctz.toNat := by
    show (x.bv.ctz.setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt size
  rw [value]
  have top := BitVec.getLsbD_true_ctz_of_ne_zero (x := x.bv) w
  rw [bit] at top
  simp only [Bool.and_eq_true,decide_eq_true_eq] at top
  by_contra ne
  have := BitVec.getLsbD_false_of_lt_ctz (x := x.bv) (i := 8*j+7) (by omega)
  rw [here] at this; cases this

theorem trailing_none (x : Std.U64) (is : x.val = 0) : (core.num.U64.trailing_zeros x).val = 64 := by
  have : x = 0#u64 := UScalar.eq_of_val_eq is
  subst this
  decide +kernel

/-- **A name that fits its eight bytes ends at the first zero, for Bald as for the Lean linker.** -/
theorem inline_exact (a : Std.Array Std.U8 8#usize) : ∃ s, bald_coff_index.inline_name a = ok s ∧ s.val = CoffNames.cut a.val := by
  have len : a.val.length = 8 := by simp
  have word := Stub.word64 a
  generalize hr : core.num.U64.from_le_bytes a = raw at word
  have onesv : bald_coff_index.inline_name.ONES.val = ones 8 := by
    unfold bald_coff_index.inline_name.ONES
    dsimp only
    rw [Stub.word64]
    decide +kernel
  obtain ⟨high,s1,s2,hv⟩ : ∃ high, bald_coff_index.inline_name.ONES <<< 7#i32 = ok high ∧
      Std.U64.wrapping_shl bald_coff_index.inline_name.ONES (IScalar.hcast .U32 7#i32) = high ∧ high.val = 128*ones 8 := by
    refine ⟨_,Straight.shl _ 7#i32 (by decide),Straight.shlU64 _ 7#i32 (by decide),?_⟩
    show (bald_coff_index.inline_name.ONES.bv <<< (7#i32 : Std.I32).toNat).toNat = _
    rw [BitVec.toNat_shiftLeft]
    change (bald_coff_index.inline_name.ONES.val <<< 7)%2^64 = _
    rw [onesv]
    decide +kernel
  let zeros : Std.U64 := (core.num.U64.wrapping_sub raw bald_coff_index.inline_name.ONES &&& ~~~raw) &&& high
  have zv : zeros.val = mark a.val := by
    let r : BitVec 64 := raw.bv
    let o : BitVec 64 := bald_coff_index.inline_name.ONES.bv
    let t : BitVec 64 := high.bv
    have : zeros.val = ((r - o &&& ~~~r) &&& t).toNat := rfl
    rw [this]
    rw [BitVec.toNat_and,BitVec.toNat_and,BitVec.toNat_sub,BitVec.toNat_not]
    change (((2^64-bald_coff_index.inline_name.ONES.val+raw.val)%2^64 &&& (2^64-1-raw.val)) &&& high.val) = _
    have := ones_lt 8
    rw [onesv,hv,word,mark,len,show 2^64-ones 8+unsigned a.val = unsigned a.val+256^8-ones 8 by omega,show (2 : Nat)^64 = 256^8 by decide]
  have found := mark_first a.val
  dsimp only at found
  obtain ⟨n,count,le,cut_⟩ : ∃ n : Nat, (core.num.U64.trailing_zeros zeros).val/8 = n ∧ n ≤ 8 ∧ CoffNames.cut a.val = a.val.take n := by
    have take : CoffNames.cut a.val = a.val.take (a.val.findIdx (· == 0#u8)) := by
      unfold CoffNames.cut
      rw [List.takeWhile_eq_take_findIdx_not]
      congr 2; funext x; cases h : x == 0#u8 <;> simp [bne,h]
    by_cases lt : a.val.findIdx (· == 0#u8) < a.val.length
    · rw [ite_eq_left lt] at found
      obtain ⟨y,is⟩ := found
      exact ⟨_,rfl,by rw [trailing zeros _ y (zv.trans is)]; omega,by rw [trailing zeros _ y (zv.trans is),take]; congr 1; omega⟩
    · rw [ite_eq_right lt] at found
      exact ⟨_,rfl,by rw [trailing_none zeros (zv.trans found)],by
        rw [trailing_none zeros (zv.trans found),take,List.take_of_length_le (by omega),List.take_of_length_le (by omega)]⟩
  have wide : (UScalar.cast .Usize (core.num.U64.trailing_zeros zeros) : Std.Usize).val = (core.num.U64.trailing_zeros zeros).val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (core.num.U64.trailing_zeros zeros).bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])))
  obtain ⟨e,r1,ev⟩ := Straight.result (Std.Usize.div_spec (UScalar.cast .Usize (core.num.U64.trailing_zeros zeros)) (y := 8#usize) (by simp))
  simp only [UScalar.ofNatCore_val_eq] at ev
  rw [wide,count] at ev
  obtain ⟨s,run,sv⟩ := Stub.head a.to_slice e (by simp; omega)
  have run : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a ⟨e⟩ = ok s := run
  refine ⟨s,?_,by rw [sv,ev,cut_]; simp⟩
  unfold bald_coff_index.inline_name
  simp only [hr,s1,s2,lift,bind_ok,bind_tc_ok]
  change (do let i6 ← UScalar.cast .Usize (core.num.U64.trailing_zeros zeros) / 8#usize
             core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a ⟨i6⟩) = _
  simp only [r1,run,bind_ok,bind_tc_ok]

#print axioms inline_exact
end CoffInline
