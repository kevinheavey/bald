import CoffLong

/-! Where a section name leads that is given as an offset, `/123` or `//AAAAAA`. -/
open Aeneas Aeneas.Std Result bald_coff bald_coff_types.sections
namespace CoffDigits
set_option linter.unusedSimpArgs false

/-- The same text for Bald and for the Lean linker. -/
def Same (l : List Std.U8) (cs : List Char) : Prop := l.map UScalar.val = cs.map Char.toNat

private theorem minus8 (x y : Std.U8) (h : y.val ≤ x.val) : ∃ z, x - y = ok z ∧ Std.U8.wrapping_sub x y = z ∧ z.val = x.val - y.val := by
  have run := Straight.sub x y h
  have := UScalar.sub_equiv x y
  rw [run] at this
  exact ⟨_,run,rfl,by have := this.2.1; omega⟩

private theorem plus8 (x y : Std.U8) (h : x.val + y.val ≤ 255) : ∃ z, x + y = ok z ∧ Std.U8.wrapping_add x y = z ∧ z.val = x.val + y.val := by
  have run := Straight.add x y (by scalar_tac)
  have := UScalar.add_equiv x y
  rw [run] at this
  exact ⟨_,run,rfl,this.2.1⟩

private theorem no_sign {b : Std.U8} (p : ¬ b = 43#u8) (q : ¬ b = 47#u8) :
    (match b with | 43#uscalar => ok (some 62#u8) | 47#uscalar => ok (some 63#u8) | _ => ok none : Result (Option Std.U8)) = ok none := by
  split
  · exact absurd rfl p
  · exact absurd rfl q
  · rfl

/-- Both take the same digit of base 64. -/
theorem digit_exact {b : Std.U8} {c : Char} (same : b.val = c.toNat) : ∃ o, base64_digit b = ok o ∧ o.map UScalar.val = PeLink.digit64 c := by
  have within (x y : Char) : (decide (x.val ≤ c.val) && decide (c.val ≤ y.val)) = decide (x.toNat ≤ b.val ∧ b.val ≤ y.toNat) := by
    rw [same,← Bool.decide_and]; rfl
  have upper : c.isUpper = decide (65 ≤ b.val ∧ b.val ≤ 90) := within 'A' 'Z'
  have lower : c.isLower = decide (97 ≤ b.val ∧ b.val ≤ 122) := within 'a' 'z'
  have number_ : c.isDigit = decide (48 ≤ b.val ∧ b.val ≤ 57) := within '0' '9'
  have is (d : Char) : (c == d) = decide (b.val = d.toNat) := by
    rw [same,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
    exact ⟨fun e => by rw [e],fun e => Char.ext (UInt32.toNat.inj e)⟩
  unfold base64_digit PeLink.digit64
  rw [upper,lower,number_,is,is,← same,show '+'.toNat = 43 from rfl,show '/'.toNat = 47 from rfl]
  have le (x y : Std.U8) : (x ≤ y) = (x.val ≤ y.val) := by rw [UScalar.le_equiv]
  simp only [le,UScalar.ofNatCore_val_eq]
  by_cases u : 65 ≤ b.val ∧ b.val ≤ 90
  · obtain ⟨z,s1,s2,zv⟩ := minus8 b 65#u8 u.1
    exact ⟨some z,by simp [u.1,u.2,s1,s2,lift],by simp [u,zv]⟩
  by_cases l : 97 ≤ b.val ∧ b.val ≤ 122
  · obtain ⟨z,s1,s2,zv⟩ := minus8 b 97#u8 l.1
    obtain ⟨w,t1,t2,wv⟩ := plus8 z 26#u8 (by rw [zv]; simp only [UScalar.ofNatCore_val_eq]; omega)
    simp only [UScalar.ofNatCore_val_eq] at zv wv
    exact ⟨some w,by simp [show 65 ≤ b.val by omega,show ¬ b.val ≤ 90 by omega,l.1,l.2,s1,s2,t1,t2,lift],by simp [u,l,wv,zv]; omega⟩
  by_cases d : 48 ≤ b.val ∧ b.val ≤ 57
  · obtain ⟨z,s1,s2,zv⟩ := minus8 b 48#u8 d.1
    obtain ⟨w,t1,t2,wv⟩ := plus8 z 52#u8 (by rw [zv]; simp only [UScalar.ofNatCore_val_eq]; omega)
    simp only [UScalar.ofNatCore_val_eq] at zv wv
    exact ⟨some w,by simp [show ¬ 65 ≤ b.val by omega,show ¬ 97 ≤ b.val by omega,d.1,d.2,s1,s2,t1,t2,lift],by simp [u,l,d,wv,zv]⟩
  by_cases p : b = 43#u8
  · subst p; exact ⟨some 62#u8,by simp; rfl,by simp⟩
  by_cases q : b = 47#u8
  · subst q; exact ⟨some 63#u8,by simp; rfl,by simp⟩
  have np : ¬ b.val = 43 := fun e => p (UScalar.eq_of_val_eq e)
  have nq : ¬ b.val = 47 := fun e => q (UScalar.eq_of_val_eq e)
  refine ⟨none,?_,by simp [u,l,d,np,nq]⟩
  have other := no_sign p q
  by_cases h1 : 65 ≤ b.val <;> by_cases h2 : b.val ≤ 90 <;> by_cases h3 : 97 ≤ b.val <;> by_cases h4 : b.val ≤ 122 <;>
    by_cases h5 : 48 ≤ b.val <;> by_cases h6 : b.val ≤ 57 <;> simp only [h1,h2,h3,h4,h5,h6,ite_true,ite_false] <;> first | exact other | (exfalso; omega)

theorem scan_exact {limit : Nat} {e : core.num.error.IntErrorKind} : ∀ {l : List Std.U8} {cs : List Char} {acc m n : Nat}, Same l cs →
    core.num.decimal.scan limit e acc (l.map UScalar.val) = .Ok m → cs.foldlM (fun n c => if c.isDigit then some (10*n+c.toNat-48) else none) acc = some n →
    m = n ∧ (acc ≤ limit → m ≤ limit) := by
  intro l
  induction l with
  | nil =>
    intro cs acc m n same run lean
    have : cs = [] := by simpa [Same] using same.symm
    subst this
    simp [core.num.decimal.scan] at run lean
    omega
  | cons b l ih =>
    intro cs acc m n same run lean
    cases cs with
    | nil => simp [Same] at same
    | cons c cs =>
    obtain ⟨head,same⟩ := List.cons.inj same
    rw [List.foldlM_cons] at lean
    by_cases d : c.isDigit = true
    · have range : 48 ≤ b.val ∧ b.val ≤ 57 := by
        rw [head]
        simp only [Char.isDigit,Bool.and_eq_true,decide_eq_true_eq] at d
        exact d
      have is : core.num.radix.digit b.val = b.val-48 := by unfold core.num.radix.digit; rw [ite_eq_left range]
      rw [List.map_cons,core.num.decimal.scan,is,ite_eq_left (by omega)] at run
      dsimp only at run
      split at run
      · cases run
      · rename_i fits
        simp only [d,ite_true,Option.bind_eq_bind,Option.bind_some] at lean
        rw [show 10*acc+c.toNat-48 = acc*10+(b.val-48) by omega] at lean
        obtain ⟨a,b'⟩ := ih same run lean
        exact ⟨a,fun _ => b' (by omega)⟩
    · simp [d] at lean

theorem loop_exact (s : Slice Std.U8) : ∀ {cs : List Char} (i : Nat) (acc v : Std.Usize) {n : Nat}, Same (s.val.drop i) cs →
    long_name_offset_loop ⟨s,i⟩ acc = ok (some v) → cs.foldlM (fun n c => (64*n+·) <$> PeLink.digit64 c) acc.val = some n → v.val = n := by
  intro cs
  induction cs with
  | nil =>
    intro i acc v n same run lean
    have none_ : s.val.drop i = [] := by simpa [Same] using same
    unfold long_name_offset_loop at run
    rw [LoopRounds.last (y := some acc) (by simp only [long_name_offset_loop.body,LoopRounds.noItem s i none_,bind_ok,bind_tc_ok,uncurry_apply_pair])] at run
    simp at run lean
    rw [← run]; exact lean
  | cons c cs ih =>
    intro i acc v n same run lean
    cases left : s.val.drop i with
    | nil => rw [left] at same; simp [Same] at same
    | cons b l =>
    rw [left] at same
    obtain ⟨head,same⟩ := List.cons.inj same
    obtain ⟨next,rest,_⟩ := LoopRounds.item s i b l left
    obtain ⟨o,digit,od⟩ := digit_exact head
    rw [List.foldlM_cons,← od] at lean
    cases o with
    | none => simp at lean
    | some d =>
    simp only [Option.map_some,Option.map_eq_map,Option.bind_eq_bind,Option.bind_some] at lean
    unfold long_name_offset_loop at run
    cases m : Usize.checked_mul acc 64#usize with
    | none =>
      rw [LoopRounds.last (y := none) (by simp only [long_name_offset_loop.body,next,digit,lift,m,core.option.Try.branch,core.option.FromResidual.from_residual,
        bind_ok,bind_tc_ok,uncurry_apply_pair])] at run
      simp at run
    | some w =>
    have wv : w.val = acc.val*64 := by
      have spec := Usize.checked_mul_bv_spec acc 64#usize
      rw [m] at spec; simpa using spec.2.1
    cases a : Usize.checked_add w (core.convert.num.FromUsizeU8.from d) with
    | none =>
      rw [LoopRounds.last (y := none) (by simp only [long_name_offset_loop.body,next,digit,lift,m,a,core.option.Try.branch,core.option.FromResidual.from_residual,
        bind_ok,bind_tc_ok,uncurry_apply_pair])] at run
      simp at run
    | some z =>
    have zv : z.val = w.val+d.val := by
      have spec := Usize.checked_add_bv_spec w (core.convert.num.FromUsizeU8.from d)
      rw [a] at spec; simpa using spec.2.1
    rw [LoopRounds.more (y := (⟨s,i+1⟩,z)) (by simp only [long_name_offset_loop.body,next,digit,lift,m,a,core.option.Try.branch,bind_ok,bind_tc_ok,uncurry_apply_pair])] at run
    refine ih (i+1) z v (by rw [rest]; exact same) run ?_
    rw [zv,wv,Nat.mul_comm]; exact lean

/-- **Bald follows a section name to the same offset as the Lean linker.** -/
theorem digits_exact {t : Str} {cs : List Char} {v : Std.Usize} {n : Nat} (same : Same t.val cs) (run : long_name_offset t = ok (some v))
    (lean : PeLink.nameOffset cs = some n) : v.val = n := by
  have slash : core.str.pattern.character '/' = [47#u8] := by decide +kernel
  unfold long_name_offset at run
  have strip : core.str.Str.strip_prefix core.str.pattern.PatternChar t '/' = ok (if t.val.head? = some 47#u8 then some (Str.dropBytes t 1) else none) := by
    unfold core.str.Str.strip_prefix core.str.pattern.width
    simp only [slash]
    cases h : t.val with
    | nil => simp [h]
    | cons b l =>
      by_cases e : b = 47#u8
      · subst e; simp [h,List.isPrefixOf]
      · have e' : ¬ 47#u8 = b := fun x => e x.symm
        simp [h,List.isPrefixOf,e,e']
  rw [strip] at run
  simp only [bind_ok,bind_tc_ok] at run
  cases cs with
  | nil => simp [PeLink.nameOffset] at lean
  | cons c cs =>
  cases h : t.val with
  | nil => rw [h] at same; simp [Same] at same
  | cons b l =>
  rw [h] at same run
  obtain ⟨head,tail_⟩ := List.cons.inj same
  by_cases e : b = 47#u8
  · subst e
    have : c = '/' := Char.ext (UInt32.toNat.inj head.symm)
    subst this
    obtain ⟨u,text,uv⟩ : ∃ u, core.str.Str.as_bytes (Str.dropBytes t 1) = ok u ∧ u.val = l := ⟨_,rfl,by simp [Str.dropBytes,h]⟩
    simp only [List.head?_cons,ite_true,text,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,
      bind_ok,bind_tc_ok] at run
    cases cs with
    | nil => simp [PeLink.nameOffset] at lean
    | cons d ds => exact loop_exact _ (cs := d :: ds) 0 0#usize v (by rw [uv]; exact tail_) run lean
  · have other : ¬ c = '/' := fun x => e (UScalar.eq_of_val_eq (by rw [head,x]; rfl))
    simp only [List.head?_cons,Option.some.injEq,e,ite_false,core.str.Str.parse,core.num.FromStrUsize,core.num.FromStrUsize.from_str,bind_ok,bind_tc_ok] at run
    have lean : (c :: cs).foldlM (fun n c => if c.isDigit then some (10*n+c.toNat-48) else none) 0 = some n := by
      unfold PeLink.nameOffset at lean
      split at lean
      · cases lean
      · simp_all
      · simp_all
      · exact lean
    have digit : c.isDigit = true := by
      by_contra no
      rw [List.foldlM_cons] at lean
      simp [no] at lean
    have range : 48 ≤ b.val := by
      rw [head]
      simp only [Char.isDigit,Bool.and_eq_true,decide_eq_true_eq] at digit
      exact digit.1
    cases r : core.num.decimal.unsigned .Usize t with
    | Err x => rw [r] at run; simp at run
    | Ok w =>
    rw [r] at run
    have run : w = v := by simpa using run
    subst run
    unfold core.num.decimal.unsigned at r
    rw [h,List.map_cons] at r
    have : core.num.decimal.split false (b.val :: l.map UScalar.val) = .Ok (false,b.val :: l.map UScalar.val) := by
      simp [core.num.decimal.split,show ¬ b.val = 43 by omega]
    rw [this] at r
    dsimp only at r
    split at r
    · cases r
    · rename_i m got
      obtain ⟨eq,le⟩ := scan_exact (l := b :: l) (cs := c :: cs) (by unfold Same; rw [List.map_cons,List.map_cons,head,tail_]) got lean
      have fits := le (Nat.zero_le _)
      have : w = ⟨BitVec.ofNat _ m⟩ := by simpa using r.symm
      rw [this,← eq]
      show (BitVec.ofNat _ m).toNat = m
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := Nat.two_pow_pos UScalarTy.Usize.numBits; omega)

#print axioms digits_exact
#print axioms digit_exact
end CoffDigits
