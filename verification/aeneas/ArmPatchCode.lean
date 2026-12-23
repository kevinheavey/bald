import AdrField
import ArmRun
import ElfReplaceRelocAarch64
import MessageText
import WordBytes

/-! Run the AArch64 code that a patch writes. A moved function's branch reaches its body and changes no register.
A stub jumps to the address in the slot, and leaves the slot's own address in `x16` for the resolver. -/
open Aeneas Aeneas.Std Result bald_elf_replace_reloc_aarch64
namespace ArmPatchCode
open CodeRun A64 WordBytes
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

theorem emitted (s : Slice Std.U32) (room : 4 * s.val.length ≤ Std.Usize.max) :
    ∃ v, code.words s = ok v ∧ v.val = bytes s.val := by
  obtain ⟨v,run,is⟩ := collected code.words.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32ArrayU84
    (fun _ => by simp [code.words.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32ArrayU84.call_mut,lift]) s room
  exact ⟨v,by simpa [code.words,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.flat_map.default] using run,is⟩

/-- Low zero bits and a value within `n` bits make a displacement that a field without the zeros holds. -/
theorem signed_bits {d : BitVec 64} {n : Nat} (pos : 0 < n) (lim : n ≤ 64) (lo : -2^(n-1) ≤ d.toInt) (hi : d.toInt < 2^(n-1)) :
    (d.setWidth n).signExtend 64 = d := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le lim,← BitVec.signExtend_eq_setWidth_of_le _ lim,
    BitVec.toInt_signExtend_eq_toInt_bmod_of_le _ lim]
  obtain ⟨c,rfl⟩ : ∃ c, n = c+1 := ⟨n-1,by omega⟩
  simp only [Nat.add_sub_cancel,pow_succ] at *
  apply Int.bmod_eq_of_le <;> push_cast <;> omega

theorem zero_bits {d : BitVec 64} {n : Nat} (h : d.toNat % 2^n = 0) (i : Nat) (lt : i < n) : d.getLsbD i = false := by
  have := congrArg (Nat.testBit · i) h
  simpa [Nat.testBit_mod_two_pow,lt,BitVec.getLsbD] using this

/-- The displacement from the branch itself, which follows any landing pad. -/
def delta (guarded : Bool) (pc target : Std.U64) : BitVec 64 := target.bv - (pc.bv + if guarded then 4#64 else 0#64)
/-- What a branch spans. -/
def Near (d : BitVec 64) : Prop := d.toNat % 4 = 0 ∧ -2^27 ≤ d.toInt ∧ d.toInt < 2^27
instance (d) : Decidable (Near d) := inferInstanceAs (Decidable (_ ∧ _))

/-- Running the code at `pc` ends at `target` and changes no register. -/
def Jumps (guarded : Bool) (code : List (BitVec 32)) (pc target : Std.U64) : Prop :=
  (guarded = true → code.head? = some 0xd503245f#32) ∧
  ∀ load reg, run (step load) pc.bv code (if guarded then 2 else 1) ⟨pc.bv,reg⟩ = some ⟨target.bv,reg⟩

theorem thunk_jumps (guarded : Bool) (pc target : Std.U64) : ∃ r, code.thunk guarded pc target = ok r ∧
    if Near (delta guarded pc target) then
      ∃ v, r = .Ok v ∧ v.val.length = (if guarded then 8 else 4) ∧ Jumps guarded (words v.val) pc target
    else ∃ message, r = .Err message := by
  have size : code.thunk_size guarded = ok (if guarded then 8#u64 else 4#u64) := by cases guarded <;> rfl
  have back : ((if guarded then 8#u64 else 4#u64) - 4#u64 : Result Std.U64) = ok (if guarded then 4#u64 else 0#u64) := by
    cases guarded <;> rfl
  have back' : Std.U64.wrapping_sub (if guarded then 8#u64 else 4#u64) 4#u64 = (if guarded then 4#u64 else 0#u64) := by
    cases guarded <;> rfl
  have same : core.num.I64.wrapping_sub (UScalar.hcast .I64 target)
      (UScalar.hcast .I64 (core.num.U64.wrapping_add pc (if guarded then 4#u64 else 0#u64))) = ⟨delta guarded pc target⟩ := by
    apply (IScalar.eq_equiv_bv_eq _ _).mpr
    change target.bv.setWidth 64 - (pc.bv + (if guarded then 4#u64 else 0#u64 : Std.U64).bv).setWidth 64 = _
    cases guarded <;> simp [delta]
  generalize gap : delta guarded pc target = d at same ⊢
  have reached : (pc.bv + if guarded then 4#64 else 0#64) + d = target.bv := by
    rw [← gap,delta,BitVec.add_comm]; exact BitVec.sub_add_cancel ..
  have parity : (⟨d⟩ &&& 3#i64 = (0#i64 : Std.I64)) ↔ d.toNat % 4 = 0 := by
    rw [IScalar.eq_equiv_bv_eq,← BitVec.toNat_inj]
    change (d &&& 3#64).toNat = 0 ↔ _
    rw [BitVec.toNat_and,show (3#64).toNat = 2^2 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  have shift : (1#i64 <<< 27#i32 : Result Std.I64) = ok 134217728#i64 := rfl
  have shift' : Std.I64.wrapping_shl 1#i64 (IScalar.hcast .U32 27#i32) = 134217728#i64 := rfl
  have minus : Std.I64.wrapping_neg 134217728#i64 = (-134217728)#i64 := rfl
  have least : massert (¬(134217728#i64 = (-9223372036854775808)#i64)) = ok () := Straight.holds _ (by decide)
  have odd : massert ((IScalar.hcast .U32 27#i32 : Std.U32) < 64#u32) = ok () := Straight.holds _ (by decide)
  have in_ := within (-134217728)#i64 134217728#i64 ⟨d⟩
  have down : (⟨d⟩ : Std.I64) >>> 2#i32 = ok ⟨d.sshiftRight 2⟩ := Straight.sar _ _ (by decide)
  have down' : Std.I64.wrapping_shr (⟨d⟩ : Std.I64) (IScalar.hcast .U32 2#i32) = ⟨d.sshiftRight 2⟩ :=
    Straight.shrI64 _ _ (by decide)
  have value : ((-134217728)#i64 : Std.I64).val ≤ (⟨d⟩ : Std.I64).val ∧ (⟨d⟩ : Std.I64).val < (134217728#i64 : Std.I64).val ↔
      -2^27 ≤ d.toInt ∧ d.toInt < 2^27 := Iff.rfl
  simp only [value] at in_
  by_cases four : d.toNat % 4 = 0
  · by_cases reach : -2^27 ≤ d.toInt ∧ d.toInt < 2^27
    · have near : Near d := ⟨four,reach⟩
      let w : Std.U32 := ⟨0x14000000#32 ||| ((d.sshiftRight 2).setWidth 32 &&& 0x3ffffff#32)⟩
      have branch : 335544320#u32 ||| (IScalar.hcast .U32 (⟨d.sshiftRight 2⟩ : Std.I64) &&& 67108863#u32) = w := by
        apply (UScalar.eq_equiv_bv_eq _ _).mpr
        change 0x14000000#32 ||| ((d.sshiftRight 2).signExtend 32 &&& 0x3ffffff#32) = _
        rw [BitVec.signExtend_eq_setWidth_of_le _ (by decide)]
      have low := zero_bits (n := 2) four
      have whole : imm26 w.bv = d := by
        rw [← signed_bits (n := 28) (by decide) (by decide) reach.1 reach.2,imm26]
        refine congrArg (BitVec.signExtend 64) ?_
        have a := low 0 (by decide)
        have b := low 1 (by decide)
        apply BitVec.eq_of_getLsbD_eq
        intro k hk
        simp only [w,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
        interval_cases k <;> simp_all [BitVec.getElem_sshiftRight]
      have kind : w.bv.extractLsb' 26 6 = 0b000101#6 := by
        apply BitVec.eq_of_getLsbD_eq
        intro k hk
        simp only [w,BitVec.getLsbD_extractLsb']
        interval_cases k <;> simp
      have other : w.bv ≠ 0xd503245f#32 := by intro h; rw [h] at kind; exact absurd kind (by decide)
      have jump (load reg) : step load w.bv ⟨pc.bv + if guarded then 4#64 else 0#64,reg⟩ = some ⟨target.bv,reg⟩ := by
        simp only [step,other,kind,ite_false,ite_true,whole,reached]
      have opened : code.thunk guarded pc target = (if guarded = true then do
          let v ← code.words (Array.to_slice (Array.make 2#usize [bald_aarch64_encoding.BTI_C,w])); ok (.Ok v)
        else do let v ← code.words (Array.to_slice (Array.make 1#usize [w])); ok (.Ok v)) := by
        simp only [code.thunk,size,back,back',bind_ok,lift,same,parity.mpr four,bne_self_eq_false,Bool.false_eq_true,ite_false,
          shift,shift',minus,least,odd,in_,reach,and_self,decide_true,ite_true,down,down',branch]
      simp only [ite_eq_left near,opened]
      cases guarded
      · obtain ⟨v,run_,is⟩ := emitted (Array.to_slice (Array.make 1#usize [w])) (by simp [Array.to_slice,Array.make]; scalar_tac)
        replace is : v.val = bytes [w] := by simpa [Array.to_slice,Array.make] using is
        refine ⟨.Ok v,?_,v,rfl,by rw [is,bytes_length]; rfl,by simp,fun load reg => ?_⟩
        · simp only [Bool.false_eq_true,ite_false,ite_true,run_,bind_ok]
        · rw [is,words_bytes]
          exact (fetch 0 0 (by decide) (by simp) rfl (by simpa using jump load reg)).trans rfl
      · obtain ⟨v,run_,is⟩ := emitted (Array.to_slice (Array.make 2#usize [bald_aarch64_encoding.BTI_C,w]))
          (by simp [Array.to_slice,Array.make]; scalar_tac)
        replace is : v.val = bytes [bald_aarch64_encoding.BTI_C,w] := by simpa [Array.to_slice,Array.make] using is
        have pad : bald_aarch64_encoding.BTI_C.bv = 0xd503245f#32 := by unfold bald_aarch64_encoding.BTI_C; rfl
        refine ⟨.Ok v,?_,v,rfl,by rw [is,bytes_length]; rfl,?_,fun load reg => ?_⟩
        · simp only [Bool.false_eq_true,ite_false,ite_true,run_,bind_ok]
        · intro _; rw [is,words_bytes]; simp [pad]
        · rw [is,words_bytes]
          exact (fetch 0 1 (by decide) (by simp) rfl (by simp [step,pad]; rfl)).trans
            ((fetch 1 0 (by decide) (by simp) rfl (by simpa using jump load reg)).trans rfl)
    · have far : ¬Near d := fun h => reach h.2
      simp only [ite_eq_right far]
      refine ⟨.Err "a thunk is out of range",?_,_,rfl⟩
      simp only [code.thunk,size,back,back',bind_ok,lift,same,parity.mpr four,bne_self_eq_false,Bool.false_eq_true,ite_false,
        shift,shift',minus,least,odd,in_,reach,decide_false,core.convert.IntoFrom.into,MessageText.owned]
  · have far : ¬Near d := fun h => four h.1
    have no : ¬(⟨d⟩ &&& 3#i64 = (0#i64 : Std.I64)) := mt parity.mp four
    simp only [ite_eq_right far]
    refine ⟨.Err "a thunk is out of range",?_,_,rfl⟩
    simp only [code.thunk,size,back,back',bind_ok,lift,same,bne_iff_ne.mpr no,ite_true,core.convert.IntoFrom.into,
      MessageText.owned]

/-- The pages between two addresses. -/
def gap (pc slot : Std.U64) : BitVec 64 := page slot.bv - page pc.bv

/-- What ADRP spans, for a slot that a load can name. -/
def Within (pc slot : Std.U64) : Prop := slot.val % 8 = 0 ∧ -2^32 ≤ (gap pc slot).toInt ∧ (gap pc slot).toInt < 2^32
instance (pc slot) : Decidable (Within pc slot) := inferInstanceAs (Decidable (_ ∧ _))

/-- A stub jumps to the address that its slot holds. That address is also in `x17`, and the slot's own in `x16`. -/
def Calls (code : List (BitVec 32)) (pc slot : Std.U64) : Prop :=
  ∀ load m, m.pc = pc.bv → ∃ m', run (step load) pc.bv code 4 m = some m' ∧ m'.pc = load slot.bv ∧
    m'.reg 16 = slot.bv ∧ m'.reg 17 = load slot.bv ∧ ∀ r, r ≠ 16 → r ≠ 17 → m'.reg r = m.reg r

theorem page_nat (x : BitVec 64) : (page x).toNat = x.toNat / 4096 * 4096 := by
  have h : page x = (x >>> 12) <<< 12 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [page]
    interval_cases k <;> simp
  have small : x.toNat < 2 ^ 64 := x.isLt
  rw [h,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

theorem page_low (x : BitVec 64) : page x + (x &&& 0xfff#64) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,page_nat,BitVec.toNat_and,show (0xfff#64).toNat = 2^12 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  have := x.isLt
  omega

theorem low_add (x : BitVec 64) (w : BitVec 32) (h : w = 0x91000210#32 ||| (x &&& 0xfff#64).setWidth 32 <<< 10) :
    imm12 w = x &&& 0xfff#64 ∧ rd w = 16 ∧ rn w = 16 ∧ w &&& 0x9f000000#32 ≠ 0x90000000#32 ∧
      w.extractLsb' 22 10 = 0b1001000100#10 := by
  subst h
  refine ⟨?_,congrArg BitVec.toNat (a₂ := 16#5) ?_,congrArg BitVec.toNat (a₂ := 16#5) ?_,fun h => ?_,?_⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [imm12,BitVec.getLsbD_setWidth,BitVec.getLsbD_extractLsb']
    interval_cases k <;> simp
  · apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp
  · apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp
  · have := congrArg (BitVec.getLsbD · 24) h; simp at this
  · apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp

theorem low_load (x : BitVec 64) (eight : x.toNat % 8 = 0) (w : BitVec 32)
    (h : w = 0xf9400211#32 ||| ((x &&& 0xfff#64).setWidth 32 >>> 3) <<< 10) :
    imm12 w <<< 3 = x &&& 0xfff#64 ∧ rd w = 17 ∧ rn w = 16 ∧ w &&& 0x9f000000#32 ≠ 0x90000000#32 ∧
      w.extractLsb' 22 10 = 0b1111100101#10 := by
  subst h
  have zero := zero_bits (n := 3) eight
  have a := zero 0 (by decide)
  have b := zero 1 (by decide)
  have c := zero 2 (by decide)
  refine ⟨?_,congrArg BitVec.toNat (a₂ := 17#5) ?_,congrArg BitVec.toNat (a₂ := 16#5) ?_,fun h => ?_,?_⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [imm12,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_setWidth,BitVec.getLsbD_extractLsb']
    interval_cases k <;> simp_all
  · apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp
  · apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp
  · have := congrArg (BitVec.getLsbD · 24) h; simp at this
  · apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp

theorem adrp_fields {w : BitVec 32} (h : w &&& 0x9f00001f#32 = 0x90000010#32) : w ≠ 0xd503245f#32 ∧
    w.extractLsb' 26 6 ≠ 0b000101#6 ∧ w &&& 0xfffffc1f#32 ≠ 0xd61f0000#32 ∧ rd w = 16 ∧ w &&& 0x9f000000#32 = 0x90000000#32 := by
  refine ⟨by rintro rfl; exact absurd h (by decide),?_⟩
  have bits (i : Nat) : (w &&& 0x9f00001f#32).getLsbD i = (0x90000010#32).getLsbD i := by rw [h]
  clear h
  refine ⟨fun h => ?_,fun h => ?_,congrArg BitVec.toNat (a₂ := 16#5) ?_,?_⟩
  · have a : (w.extractLsb' 26 6).getLsbD 5 = (0b000101#6).getLsbD 5 := by rw [h]
    have b := bits 31; clear h bits; simp at a b; simp_all
  · have a : (w &&& 0xfffffc1f#32).getLsbD 4 = (0xd61f0000#32).getLsbD 4 := by rw [h]
    have b := bits 4; clear h bits; simp at a b; simp_all
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have b := bits k
    clear bits
    interval_cases k <;> simp at b ⊢ <;> simp_all

/-- A load or an add is none of the instructions tested before it. -/
theorem later {w : BitVec 32} {k : BitVec 10} (h : w.extractLsb' 22 10 = k) (known : k = 0b1111100101#10 ∨ k = 0b1001000100#10) :
    w ≠ 0xd503245f#32 ∧ w.extractLsb' 26 6 ≠ 0b000101#6 ∧ w &&& 0xfffffc1f#32 ≠ 0xd61f0000#32 := by
  refine ⟨by rintro rfl; rcases known with rfl | rfl <;> exact absurd h (by decide),fun g => ?_,fun g => ?_⟩
  · have a : (w.extractLsb' 26 6).getLsbD 5 = (0b000101#6).getLsbD 5 := by rw [g]
    have b : (w.extractLsb' 22 10).getLsbD 9 = k.getLsbD 9 := by rw [h]
    clear h g; rcases known with rfl | rfl <;> simp at a b <;> simp_all
  · have a : (w &&& 0xfffffc1f#32).getLsbD 25 = (0xd61f0000#32).getLsbD 25 := by rw [g]
    have b : (w.extractLsb' 22 10).getLsbD 3 = k.getLsbD 3 := by rw [h]
    clear h g; rcases known with rfl | rfl <;> simp at a b <;> simp_all

/-- ADRP spans the pages between the two addresses. -/
theorem spans (pc slot : Std.U64) (fits : Within pc slot) (w : BitVec 32)
    (field : AdrField.adrField w = ((gap pc slot).sshiftRight 12).setWidth 21) : pages w = gap pc slot := by
  have clear : (gap pc slot).toNat % 2^12 = 0 := by
    rw [gap,BitVec.toNat_sub,page_nat,page_nat]
    have := pc.bv.isLt; have := slot.bv.isLt; omega
  have zero := zero_bits clear
  rw [← signed_bits (n := 33) (by decide) (by decide) fits.2.1 fits.2.2,pages]
  refine congrArg (BitVec.signExtend 64) ?_
  have bits (i : Nat) (lt : i < 21) := congrArg (BitVec.getLsbD · i) field
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rcases Nat.lt_or_ge k 12 with l | l
  · have := zero k l
    rw [BitVec.getLsbD_append]; simp [l,this]
  · have := bits (k - 12) (by omega)
    simp only [AdrField.adrField,BitVec.getLsbD_append,BitVec.getLsbD_setWidth,BitVec.getLsbD_sshiftRight] at this ⊢
    interval_cases k <;> simp_all

/-- The four words that a stub in range is made of. -/
theorem stub_words (pc slot : Std.U64) (fits : Within pc slot) (a low : Std.U32) (v : alloc.vec.Vec Std.U8)
    (is : UScalar.cast .U32 (slot &&& 4095#u64) = low)
    (made : bald_elf_replace_reloc_aarch64.bald_aarch64_encoding.patch_adr 0x90000010#u32
      ⟨(gap pc slot).sshiftRight 12⟩ = ok a)
    (run_ : code.words (Array.to_slice (Array.make 4#usize [a,
      ⟨0xf9400211#32 ||| (low.bv >>> 3) <<< 10⟩,
      ⟨0x91000210#32 ||| low.bv <<< 10⟩,0xd61f0220#u32])) = ok v) :
    code.stub pc slot = ok (.Ok v) := by
  obtain ⟨eight,near⟩ := fits
  have same : core.num.I64.wrapping_sub (UScalar.hcast .I64 (slot &&& ~~~4095#u64)) (UScalar.hcast .I64 (pc &&& ~~~4095#u64)) =
      ⟨gap pc slot⟩ := by
    apply (IScalar.eq_equiv_bv_eq _ _).mpr
    change (slot.bv &&& ~~~0xfff#64).setWidth 64 - (pc.bv &&& ~~~0xfff#64).setWidth 64 = _
    simp only [BitVec.setWidth_eq]; rfl
  have value : (⟨(gap pc slot).sshiftRight 12⟩ : Std.I64).val = (gap pc slot).toInt / 4096 := by
    change (BitVec.sshiftRight _ 12).toInt = _
    rw [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow]; rfl
  have down : (⟨gap pc slot⟩ : Std.I64) >>> 12#i32 = ok ⟨(gap pc slot).sshiftRight 12⟩ := Straight.sar _ _ (by decide)
  have down' : Std.I64.wrapping_shr (⟨gap pc slot⟩ : Std.I64) (IScalar.hcast .U32 12#i32) = ⟨(gap pc slot).sshiftRight 12⟩ :=
    Straight.shrI64 _ _ (by decide)
  have parity : (slot &&& 7#u64 = 0#u64) ↔ slot.val % 8 = 0 := by
    rw [UScalar.eq_equiv_bv_eq,← BitVec.toNat_inj]
    change (slot.bv &&& 7#64).toNat = 0 ↔ _
    rw [BitVec.toNat_and,show (7#64).toNat = 2^3 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod]; rfl
  have shift : (1#i64 <<< 20#i32 : Result Std.I64) = ok 1048576#i64 := rfl
  have shift' : Std.I64.wrapping_shl 1#i64 (IScalar.hcast .U32 20#i32) = 1048576#i64 := rfl
  have minus : Std.I64.wrapping_neg 1048576#i64 = (-1048576)#i64 := rfl
  have least : massert (¬(1048576#i64 = (-9223372036854775808)#i64)) = ok () := Straight.holds _ (by decide)
  have odd : massert ((IScalar.hcast .U32 20#i32 : Std.U32) < 64#u32) = ok () := Straight.holds _ (by decide)
  have in_ := within (-1048576)#i64 1048576#i64 ⟨(gap pc slot).sshiftRight 12⟩
  have reach : ((-1048576)#i64 : Std.I64).val ≤ (⟨(gap pc slot).sshiftRight 12⟩ : Std.I64).val ∧
      (⟨(gap pc slot).sshiftRight 12⟩ : Std.I64).val < (1048576#i64 : Std.I64).val ↔
      -2^32 ≤ (gap pc slot).toInt ∧ (gap pc slot).toInt < 2^32 := by
    rw [value]; change -1048576 ≤ _ ∧ _ < (1048576 : Int) ↔ _; omega
  simp only [reach] at in_
  subst is
  let low : Std.U32 := UScalar.cast .U32 (slot &&& 4095#u64)
  have up : (UScalar.cast .U32 (slot &&& 4095#u64) : Std.U32) >>> 3#i32 = ok ⟨low.bv >>> 3⟩ := Straight.shr _ _ (by decide)
  have up' : (⟨low.bv >>> 3⟩ : Std.U32) <<< 10#i32 = ok ⟨(low.bv >>> 3) <<< 10⟩ := Straight.shl _ _ (by decide)
  have up'' : (UScalar.cast .U32 (slot &&& 4095#u64) : Std.U32) <<< 10#i32 = ok ⟨low.bv <<< 10⟩ := Straight.shl _ _ (by decide)
  have wrap : Std.U32.wrapping_shr (UScalar.cast .U32 (slot &&& 4095#u64)) (IScalar.hcast .U32 3#i32) = ⟨low.bv >>> 3⟩ :=
    Straight.shrU32 _ _ (by decide)
  have wrap' : Std.U32.wrapping_shl ⟨low.bv >>> 3⟩ (IScalar.hcast .U32 10#i32) = ⟨(low.bv >>> 3) <<< 10⟩ :=
    Straight.shlU32 _ _ (by decide)
  have wrap'' : Std.U32.wrapping_shl (UScalar.cast .U32 (slot &&& 4095#u64)) (IScalar.hcast .U32 10#i32) = ⟨low.bv <<< 10⟩ :=
    Straight.shlU32 _ _ (by decide)
  simp only [code.stub,lift,bind_ok,same,down,down',parity.mpr eight,bne_self_eq_false,Bool.false_eq_true,ite_false,
    shift,shift',minus,least,odd,in_,near,and_self,decide_true,ite_true,made,up,up',up'',wrap,wrap',wrap'']
  exact Straight.pass run_ _

theorem stub_calls (pc slot : Std.U64) : ∃ r, code.stub pc slot = ok r ∧
    if Within pc slot then ∃ v, r = .Ok v ∧ v.val.length = 16 ∧ Calls (words v.val) pc slot
    else ∃ message, r = .Err message := by
  have same : core.num.I64.wrapping_sub (UScalar.hcast .I64 (slot &&& ~~~4095#u64)) (UScalar.hcast .I64 (pc &&& ~~~4095#u64)) =
      ⟨gap pc slot⟩ := by
    apply (IScalar.eq_equiv_bv_eq _ _).mpr
    change (slot.bv &&& ~~~0xfff#64).setWidth 64 - (pc.bv &&& ~~~0xfff#64).setWidth 64 = _
    simp only [BitVec.setWidth_eq]; rfl
  have value : (⟨(gap pc slot).sshiftRight 12⟩ : Std.I64).val = (gap pc slot).toInt / 4096 := by
    change (BitVec.sshiftRight _ 12).toInt = _
    rw [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow]; rfl
  have down : (⟨gap pc slot⟩ : Std.I64) >>> 12#i32 = ok ⟨(gap pc slot).sshiftRight 12⟩ := Straight.sar _ _ (by decide)
  have down' : Std.I64.wrapping_shr (⟨gap pc slot⟩ : Std.I64) (IScalar.hcast .U32 12#i32) = ⟨(gap pc slot).sshiftRight 12⟩ :=
    Straight.shrI64 _ _ (by decide)
  have parity : (slot &&& 7#u64 = 0#u64) ↔ slot.val % 8 = 0 := by
    rw [UScalar.eq_equiv_bv_eq,← BitVec.toNat_inj]
    change (slot.bv &&& 7#64).toNat = 0 ↔ _
    rw [BitVec.toNat_and,show (7#64).toNat = 2^3 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod]; rfl
  have shift : (1#i64 <<< 20#i32 : Result Std.I64) = ok 1048576#i64 := rfl
  have shift' : Std.I64.wrapping_shl 1#i64 (IScalar.hcast .U32 20#i32) = 1048576#i64 := rfl
  have minus : Std.I64.wrapping_neg 1048576#i64 = (-1048576)#i64 := rfl
  have least : massert (¬(1048576#i64 = (-9223372036854775808)#i64)) = ok () := Straight.holds _ (by decide)
  have odd : massert ((IScalar.hcast .U32 20#i32 : Std.U32) < 64#u32) = ok () := Straight.holds _ (by decide)
  have in_ := within (-1048576)#i64 1048576#i64 ⟨(gap pc slot).sshiftRight 12⟩
  have reach : ((-1048576)#i64 : Std.I64).val ≤ (⟨(gap pc slot).sshiftRight 12⟩ : Std.I64).val ∧
      (⟨(gap pc slot).sshiftRight 12⟩ : Std.I64).val < (1048576#i64 : Std.I64).val ↔
      -2^32 ≤ (gap pc slot).toInt ∧ (gap pc slot).toInt < 2^32 := by
    rw [value]; change -1048576 ≤ _ ∧ _ < (1048576 : Int) ↔ _; omega
  simp only [reach] at in_
  by_cases eight : slot.val % 8 = 0
  · by_cases near : -2^32 ≤ (gap pc slot).toInt ∧ (gap pc slot).toInt < 2^32
    · have fits : Within pc slot := ⟨eight,near⟩
      obtain ⟨a,made,field,kept⟩ := AdrField.patch_adr_field 0x90000010#u32 ⟨(gap pc slot).sshiftRight 12⟩
      replace made : bald_elf_replace_reloc_aarch64.bald_aarch64_encoding.patch_adr 0x90000010#u32
        ⟨(gap pc slot).sshiftRight 12⟩ = ok a := made
      have over := spans pc slot fits a.bv field
      let low : Std.U32 := UScalar.cast .U32 (slot &&& 4095#u64)
      let b : Std.U32 := ⟨0xf9400211#32 ||| (low.bv >>> 3) <<< 10⟩
      let c : Std.U32 := ⟨0x91000210#32 ||| low.bv <<< 10⟩
      obtain ⟨b1,b2,b3,b4,b5⟩ := low_load slot.bv eight b.bv rfl
      obtain ⟨c1,c2,c3,c4,c5⟩ := low_add slot.bv c.bv rfl
      obtain ⟨v,run_,is⟩ := emitted (Array.to_slice (Array.make 4#usize [a,b,c,0xd61f0220#u32]))
        (by simp [Array.to_slice,Array.make]; scalar_tac)
      replace is : v.val = bytes [a,b,c,0xd61f0220#u32] := by simpa [Array.to_slice,Array.make] using is
      simp only [ite_eq_left fits]
      refine ⟨.Ok v,?_,v,rfl,by rw [is,bytes_length]; rfl,?_⟩
      · exact stub_words pc slot fits a low v rfl made run_
      · rw [is,words_bytes]
        intro load m start
        obtain ⟨a1,a2,a3,a4,a5⟩ := adrp_fields kept
        obtain ⟨b6,b7,b8⟩ := later b5 (.inl rfl)
        obtain ⟨c6,c7,c8⟩ := later c5 (.inr rfl)
        have at_ : page pc.bv + pages a.bv = page slot.bv := by
          rw [over,gap,BitVec.add_comm]; exact BitVec.sub_add_cancel ..
        have one : step load a.bv m = some ⟨pc.bv + 4#64,m.set 16 (page slot.bv)⟩ := by
          simp only [step,a1,a2,a3,a4,a5,false_and,ite_false,ite_true,start,at_]; rfl
        have two (m : Machine) (r : m.reg 16 = page slot.bv) :
            step load b.bv m = some ⟨m.pc + 4#64,m.set 17 (load slot.bv)⟩ := by
          simp only [step,b6,b7,b8,b2,b3,b4,b5,false_and,ite_false,ite_true,r,b1,page_low]; rfl
        have three (m : Machine) (r : m.reg 16 = page slot.bv) :
            step load c.bv m = some ⟨m.pc + 4#64,m.set 16 slot.bv⟩ := by
          simp only [step,c6,c7,c8,c2,c3,c4,c5,false_and,ite_false,r,c1,page_low]; rfl
        have four (m : Machine) : step load 0xd61f0220#32 m = some ⟨m.reg 17,m.reg⟩ := by
          have x : rn 0xd61f0220#32 = 17 := by decide
          simp [step,x]
        refine ⟨_,(fetch 0 3 (by decide) (by simp [start]) rfl one).trans
          ((fetch 1 2 (by decide) (by simp) rfl (two _ (by simp [Machine.set]))).trans
            ((fetch 2 1 (by decide) (by simp [BitVec.add_assoc]) rfl (three _ (by simp [Machine.set]))).trans
              ((fetch 3 0 (by decide) (by simp [BitVec.add_assoc]) rfl (four _)).trans rfl))),?_,?_,?_,?_⟩
        · simp [Machine.set]
        · simp [Machine.set]
        · simp [Machine.set]
        · intro r x y; simp [Machine.set,x,y]
    · have far : ¬Within pc slot := fun h => near h.2
      simp only [ite_eq_right far]
      refine ⟨.Err "a stub is out of range",?_,_,rfl⟩
      simp only [code.stub,lift,bind_ok,same,down,down',parity.mpr eight,bne_self_eq_false,Bool.false_eq_true,ite_false,
        shift,shift',minus,least,odd,in_,near,decide_false,core.convert.IntoFrom.into,MessageText.owned]
  · have far : ¬Within pc slot := fun h => eight h.1
    simp only [ite_eq_right far]
    refine ⟨.Err "a stub is out of range",?_,_,rfl⟩
    simp only [code.stub,lift,bind_ok,same,down,down',bne_iff_ne.mpr (mt parity.mp eight),ite_true,core.convert.IntoFrom.into,
      MessageText.owned]

#print axioms thunk_jumps
#print axioms stub_calls

end ArmPatchCode
