import MachoChainWords

/-! The steps around the words: which addends stay inside, which strides fit,
and how a patch gives a word another stride. -/
open Aeneas Aeneas.Std Result
open bald_macho_chain_encoding hiding pack
open MachoLink.Tables (pack fits fits_cons fits_nil)
open MachoLink.Tables.Chain (Slot encode payload)
namespace MachoChainWords
set_option linter.unusedSimpArgs false

/-- An addend stays in the word exactly when the reference keeps it there.
Only arm64e has authenticated pointers. -/
theorem kept (arm : Bool) (au : Option bald_macho_chain_encoding.Auth) (d : Std.I64) (alone : arm = false → au = none) :
    inline_bind_addend_fits arm au d = ok (MachoLink.Tables.Chain.inline arm (au.map auth) d.val) := by
  cases arm with
  | false =>
    obtain rfl := alone rfl
    have lo : (0#i64 ≤ d) ↔ 0 ≤ d.val := by scalar_tac
    simp [inline_bind_addend_fits,core.ops.range.RangeInclusive.new,core.ops.range.RangeInclusive.contains,
      MachoLink.Tables.Chain.inline,core.cmp.impls.PartialOrdI64.le,lo]
    by_cases h : d.val < 0
    · simp [h,show ¬ 0 ≤ d.val by omega]
    · simp [h,show 0 ≤ d.val by omega]; omega
  | true =>
    cases au with
    | some a =>
      have z : (d = 0#i64) ↔ d.val = 0 := by scalar_tac
      simp [inline_bind_addend_fits,MachoLink.Tables.Chain.inline,z]
    | none =>
      have bound : (⟨1#64 <<< 18⟩ : Std.I64) = 262144#i64 := by rfl
      have less : (d < 262144#i64) ↔ d.val < 262144 := by scalar_tac
      have more : ((-262144)#i64 ≤ d) ↔ -262144 ≤ d.val := by scalar_tac
      have neg : Std.I64.wrapping_neg 262144#i64 = (-262144)#i64 := by rfl
      have neg' : (-. 262144#i64 : Result Std.I64) = ok (-262144)#i64 := by rfl
      straight [inline_bind_addend_fits]
      have bound : (262144#64#iscalar : Std.I64) = 262144#i64 := rfl
      simp [bound,neg,neg',core.cmp.impls.PartialOrdI64.le,core.cmp.impls.PartialOrdI64.lt,core.ops.range.Range.contains,MachoLink.Tables.Chain.inline,
        MachoLink.Tables.signedFits,less,more]
      by_cases h : -262144 ≤ d.val <;> simp [h]

/-- A stride is accepted exactly when the word has room for it. -/
theorem stride (arm : Bool) (n : Std.U64) :
    Stride.checked arm n = ok (if n.val < 2 ^ (if arm then 11 else 12) then some n else none) := by
  cases arm
  · by_cases h : n.val < 2 ^ 12
    · have : n.val ≤ 4095 := by omega
      simp [Stride.checked,next_max,this,show n.val < 4096 from h,core.bool.Bool.then_some]
    · have : ¬ n.val ≤ 4095 := by omega
      simp [Stride.checked,next_max,this,show ¬ n.val < 4096 from h,core.bool.Bool.then_some]
  · by_cases h : n.val < 2 ^ 11
    · have : n.val ≤ 2047 := by omega
      simp [Stride.checked,next_max,this,show n.val < 2048 from h,core.bool.Bool.then_some]
    · have : ¬ n.val ≤ 2047 := by omega
      simp [Stride.checked,next_max,this,show ¬ n.val < 2048 from h,core.bool.Bool.then_some]

/-- A field of `n` bits at 51, as a mask gives it. -/
private theorem link_word (w m : BitVec 64) (n : Nat) (few : 51 + n ≤ 64) (hm : m = BitVec.ofNat 64 (2 ^ n - 1)) :
    ((w &&& m <<< 51) >>> 51).toNat = w.toNat / 2 ^ 51 % 2 ^ n ∧
    (w &&& m <<< 51).toNat = 2 ^ 51 * (w.toNat / 2 ^ 51 % 2 ^ n) ∧
    ∀ y : BitVec 64, y.toNat < 2 ^ n → y <<< 51 &&& m <<< 51 = y <<< 51 := by
  have mv : m.toNat = 2 ^ n - 1 := by
    rw [hm,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega)))
  have shift : (w &&& m <<< 51) = ((w >>> 51) &&& m) <<< 51 := by
    ext i hi
    simp only [BitVec.getElem_and,BitVec.getElem_shiftLeft,BitVec.getElem_ushiftRight]
    by_cases h : i < 51
    · simp [h]
    · simp [h,show 51 + (i - 51) = i by omega,BitVec.getLsbD_eq_getElem hi]
  have low : ((w >>> 51) &&& m).toNat = w.toNat / 2 ^ 51 % 2 ^ n := by
    rw [OrFields.mask _ _ n mv,OrFields.high]
  have less : w.toNat / 2 ^ 51 % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos _)
  have : 2 ^ n ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) (by omega)
  have up : (((w >>> 51) &&& m) <<< 51).toNat = 2 ^ 51 * (w.toNat / 2 ^ 51 % 2 ^ n) := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,low]; omega
  refine ⟨?_,?_,?_⟩
  · rw [shift,OrFields.high,up]; omega
  · rw [shift,up]
  · intro y hy
    have same : y &&& m = y := BitVec.eq_of_toNat_eq (by rw [OrFields.mask _ _ n mv]; exact Nat.mod_eq_of_lt hy)
    rw [← BitVec.shiftLeft_and_distrib,same]

/-- The parts that `split_link` and `join_link` work with. -/
private theorem parts (arm : Bool) (w next : Std.U64) (n : Nat) (hn : n = if arm then 11 else 12)
    (small : next.val < 2 ^ n) :
    ∃ p l r, split_link w arm = ok (p,l) ∧ l.val = w.val / 2 ^ 51 % 2 ^ n ∧ @join_link arm p next = ok r ∧
      r.val + 2 ^ 51 * (w.val / 2 ^ 51 % 2 ^ n) = w.val + 2 ^ 51 * next.val := by
  have go : ∀ m : BitVec 64, m = BitVec.ofNat 64 (2 ^ n - 1) → 51 + n ≤ 64 →
      (⟨(w.bv &&& m <<< 51) >>> 51⟩ : Std.U64).val = w.val / 2 ^ 51 % 2 ^ n ∧
      (⟨w.bv &&& ~~~(m <<< 51) ||| next.bv <<< 51⟩ : Std.U64).val + 2 ^ 51 * (w.val / 2 ^ 51 % 2 ^ n) =
        w.val + 2 ^ 51 * next.val := by
    intro m hm few
    obtain ⟨a,b,c⟩ := link_word w.bv m n few hm
    refine ⟨a,?_⟩
    change (w.bv &&& ~~~(m <<< 51) ||| next.bv <<< 51).toNat + _ = _
    have cut := OrFields.cut w.bv (m <<< 51)
    have up : (next.bv <<< 51).toNat = 2 ^ 51 * next.val := by
      rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
      change next.val * 2 ^ 51 % 2 ^ 64 = _
      have : 2 ^ n ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [OrFields.refill _ _ _ (c _ small),up]
    change (w.bv &&& m <<< 51).toNat = 2 ^ 51 * (w.val / 2 ^ 51 % 2 ^ n) at b
    change _ = w.val at cut
    omega
  cases arm
  · obtain rfl : n = 12 := hn
    obtain ⟨a,b⟩ := go 4095#64 (by decide) (by decide)
    refine ⟨⟨w.bv &&& ~~~(4095#64 <<< 51)⟩,⟨(w.bv &&& 4095#64 <<< 51) >>> 51⟩,_,?_,a,?_,b⟩
    · straight [split_link,next_max,NEXT_SHIFT,Bool.false_eq_true,ite_true,ite_false,Straight.shlBy,Straight.shrBy,Straight.shlU64By,OrFields.shrU64By]
    · straight [join_link,NEXT_SHIFT,Straight.shlBy,Straight.shlU64By]
  · obtain rfl : n = 11 := hn
    obtain ⟨a,b⟩ := go 2047#64 (by decide) (by decide)
    refine ⟨⟨w.bv &&& ~~~(2047#64 <<< 51)⟩,⟨(w.bv &&& 2047#64 <<< 51) >>> 51⟩,_,?_,a,?_,b⟩
    · straight [split_link,next_max,NEXT_SHIFT,Bool.false_eq_true,ite_true,ite_false,Straight.shlBy,Straight.shrBy,Straight.shlU64By,OrFields.shrU64By]
    · straight [join_link,NEXT_SHIFT,Straight.shlBy,Straight.shlU64By]

/-- Taking a word apart and putting it together with another stride gives
the word that has the same contents and that stride. -/
theorem relinked (arm : Bool) (s : Slot) (old : Nat) (w next : Std.U64) (made : encode arm s old = .ok w.val)
    (small : next.val < 2 ^ (if arm then 11 else 12)) :
    ∃ p l r, split_link w arm = ok (p,l) ∧ l.val = old ∧ @join_link arm p next = ok r ∧
      encode arm s next.val = .ok r.val := by
  simp only [encode,CoreLink.bind_ok,CoreLink.require_ok,Bool.and_eq_true] at made
  obtain ⟨q,hq,_,⟨inner,outer⟩,e⟩ := made
  have e := Except.ok.inj e
  cases arm
  · obtain ⟨p,l,r,split,hl,join,sum⟩ := parts false w next 12 rfl small
    simp only [Bool.false_eq_true,ite_false,fits_cons,pack,Nat.reducePow] at small sum hl outer e
    have mid : w.val / 2251799813685248 % 4096 = old := by omega
    rw [mid] at sum hl
    refine ⟨p,l,r,split,hl,join,encodes hq inner ?_ ?_⟩ <;>
      simp only [Bool.false_eq_true,ite_false,fits_cons,fits_nil,pack,Nat.reducePow,and_true] <;> omega
  · obtain ⟨p,l,r,split,hl,join,sum⟩ := parts true w next 11 rfl small
    simp only [ite_true,fits_cons,pack,Nat.reducePow] at small sum hl outer e
    have mid : w.val / 2251799813685248 % 2048 = old := by omega
    rw [mid] at sum hl
    refine ⟨p,l,r,split,hl,join,encodes hq inner ?_ ?_⟩ <;>
      simp only [ite_true,fits_cons,fits_nil,pack,Nat.reducePow,and_true] <;> omega

/-- A word that ends its chain has nothing in the field, so it takes a
stride as it is. -/
theorem linked (arm : Bool) (s : Slot) (w next : Std.U64) (made : encode arm s 0 = .ok w.val)
    (small : next.val < 2 ^ (if arm then 11 else 12)) :
    ∃ r, @join_link arm w next = ok r ∧ encode arm s next.val = .ok r.val := by
  obtain ⟨p,l,r,split,hl,join,is⟩ := relinked arm s 0 w next made small
  suffices p = w by subst this; exact ⟨r,join,is⟩
  have same : ∀ (m : BitVec 64) (n : Nat), m = BitVec.ofNat 64 (2 ^ n - 1) → 51 + n ≤ 64 →
      ((w.bv &&& m <<< 51) >>> 51).toNat = 0 → (⟨w.bv &&& ~~~(m <<< 51)⟩ : Std.U64) = w := by
    intro m n hm few zero
    obtain ⟨a,b,_⟩ := link_word w.bv m n few hm
    rw [← a,zero] at b
    have cut := OrFields.cut w.bv (m <<< 51)
    apply UScalar.eq_of_val_eq
    change (w.bv &&& ~~~(m <<< 51)).toNat = w.bv.toNat
    omega
  cases arm
  · have run : split_link w false = ok (⟨w.bv &&& ~~~(4095#64 <<< 51)⟩,⟨(w.bv &&& 4095#64 <<< 51) >>> 51⟩) := by
      straight [split_link,next_max,NEXT_SHIFT,Bool.false_eq_true,ite_true,ite_false,Straight.shlBy,Straight.shrBy,Straight.shlU64By,OrFields.shrU64By]
    rw [split] at run
    simp only [ok.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    exact same _ 12 (by decide) (by decide) hl
  · have run : split_link w true = ok (⟨w.bv &&& ~~~(2047#64 <<< 51)⟩,⟨(w.bv &&& 2047#64 <<< 51) >>> 51⟩) := by
      straight [split_link,next_max,NEXT_SHIFT,Bool.false_eq_true,ite_true,ite_false,Straight.shlBy,Straight.shrBy,Straight.shlU64By,OrFields.shrU64By]
    rw [split] at run
    simp only [ok.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    exact same _ 11 (by decide) (by decide) hl

#print axioms kept
#print axioms stride
#print axioms relinked
#print axioms linked

end MachoChainWords
