import LeFields
import PeRelocApply

/-! The instructions that Bald adds to reach a target. Each word is the
reference's rule applied to an instruction with an empty field. -/
open Aeneas Aeneas.Std Result bald_pe_reloc_field bald_pe_reloc_field.bald_pe_output_field
open PeLink PeLink.Reloc PeField PeRelocWord PeRelocArm PeRelocRule PeRelocApply
namespace PeRelocThunk
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

theorem put_at (out : Slice Std.U8) (k : Std.Usize) (v : Std.U32) (room : k.val + 4 ≤ out.val.length) :
    ∃ r, bald_binary_read.endian.ByteOrder.put_at.default
        (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out k v = ok r ∧
      r.val = LeFields.set out.val k.val v := by
  obtain ⟨n,a,back,r,add,wadd,cut,copy,put,is⟩ := LeFields.put out k v room
  refine ⟨r,?_,is⟩
  rw [← put]
  simp only [bald_binary_read.endian.ByteOrder.put_at.default,
    U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,core.ops.index.IndexMutSlice,add,wadd,lift,bind_ok,cut,uncurry,
    U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.to_bytes,
    bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
    Array.Insts.CoreConvertAsRefSlice.as_ref]
  exact Straight.pass copy _

/-- The file holds `ws` at its start and is the same elsewhere, or nothing
changed. -/
def Three (file after : Slice Std.U8) (r : core.result.Result Unit Failure) (ws : Option (Nat × Nat × Nat)) : Prop :=
  match if 12 ≤ file.val.length then ws else none with
  | some (a,b,c) => r = .Ok () ∧ after.val.length = file.val.length ∧
      word after.val 0 4 = a ∧ word after.val 4 4 = b ∧ word after.val 8 4 = c ∧
      ∀ i, 12 ≤ i → after.val[i]? = file.val[i]?
  | none => (∃ e, r = .Err e) ∧ after = file

theorem write_three (file : Slice Std.U8) (a b c : Std.U32) :
    ∃ r after, thunk.write_three file a b c = ok (r,after) ∧ Three file after r (some (a.val,b.val,c.val)) := by
  have len : (Slice.len file).val = file.val.length := rfl
  have twelve : (12#usize).val = 12 := rfl
  by_cases short : Slice.len file < 12#usize
  · have short' : (Slice.len file).val < (12#usize).val := short
    exact ⟨_,_,by follow [thunk.write_three,short],by simp [Three,show ¬12 ≤ file.val.length by omega]⟩
  · have short' : ¬(Slice.len file).val < (12#usize).val := short
    have room : 12 ≤ file.val.length := by omega
    obtain ⟨x,p1,e1⟩ := put_at file 0#usize a (by change 0 + 4 ≤ _; omega)
    obtain ⟨y,p2,e2⟩ := put_at x 4#usize b (by rw [e1,LeFields.set_length]; change 4 + 4 ≤ _; omega)
    obtain ⟨z,p3,e3⟩ := put_at y 8#usize c (by rw [e2,LeFields.set_length,e1,LeFields.set_length]; change 8 + 4 ≤ _; omega)
    change x.val = LeFields.set file.val 0 a at e1
    change y.val = LeFields.set x.val 4 b at e2
    change z.val = LeFields.set y.val 8 c at e3
    refine ⟨_,_,by follow [thunk.write_three,short,p1,p2,p3],?_⟩
    simp only [Three,room,ite_true,true_and]
    rw [e3,e2,e1]
    refine ⟨by simp only [LeFields.set_length],?_,?_,?_,fun i h => ?_⟩
    · change LeFields.word _ 0 = _
      simp (disch := (try simp only [LeFields.set_length]) <;> omega) only [LeFields.word_self,LeFields.word_other]
    · change LeFields.word _ 4 = _
      simp (disch := (try simp only [LeFields.set_length]) <;> omega) only [LeFields.word_self,LeFields.word_other]
    · change LeFields.word _ 8 = _
      simp (disch := (try simp only [LeFields.set_length]) <;> omega) only [LeFields.word_self]
    · simp (disch := (try simp only [LeFields.set_length]) <;> omega) only [LeFields.set_other]

/-- The result of a function that computes one word, or refuses. -/
def Word (r : core.result.Result Std.U32 Failure) (w : Option Nat) : Prop :=
  match w with
  | some w => ∃ x, r = .Ok x ∧ x.val = w
  | none => ∃ e, r = .Err e

def at_ (a : Std.U64) : Place := {base := 0, field := a.val}
def goal (t : Std.U64) : Target := {rva := t.val}

theorem page (a t : Std.U64) : new ⟨.page,.adr⟩ (at_ a) (goal t) 0x90000010 =
    let v : Int := (t.val / 4096 : Nat) - (a.val / 4096 : Nat)
    if -2 ^ 20 ≤ v ∧ v < 2 ^ 20 then some (adr 0x90000010 v) else none := by
  rw [adr_moving _ _ _ _ rfl]
  have zero : extend 21 (bits 0x90000010 5 19 * 4 + bits 0x90000010 29 2) = 0 := by decide
  rw [zero]
  simp only [Formula.compute,Except.toOption,Option.bind,at_,goal,Int.add_zero]
  norm_cast

theorem adrp_x16 (a t : Std.U64) : ∃ r, thunk.adrp_x16 a t = ok r ∧ Word r (new ⟨.page,.adr⟩ (at_ a) (goal t) 0x90000010) := by
  have big : a.bv.toNat < 2 ^ 64 := a.bv.isLt
  have big : a.val < 2 ^ 64 := big
  have big' : t.bv.toNat < 2 ^ 64 := t.bv.isLt
  have big' : t.val < 2 ^ 64 := big'
  obtain ⟨x,p1,p1',v1⟩ := right64I t 12#i32 (by decide)
  obtain ⟨y,p2,p2',v2⟩ := right64I a 12#i32 (by decide)
  change x.val = t.val / 4096 at v1
  change y.val = a.val / 4096 at v2
  obtain ⟨d,p3,p3',v3⟩ := minus64 _ _ (small64 x (by omega)) (small64 y (by omega)) (by omega)
  have limits : ∀ l h : Std.I64, l.val = -1048576 → h.val = 1048576 →
      decide (l.val ≤ d.val ∧ d.val < h.val) = decide (-2 ^ 20 ≤ d.val ∧ d.val < 2 ^ 20) := by
    intro l h hl hh; rw [hl,hh]; norm_num
  rw [page]
  simp only []
  rw [show ((t.val / 4096 : Nat) - (a.val / 4096 : Nat) : Int) = d.val by rw [v3,v1,v2]]
  by_cases near : -2 ^ 20 ≤ d.val ∧ d.val < 2 ^ 20
  · obtain ⟨w,run,vw⟩ := patch_adr 2415919120#u32 d
    refine ⟨.Ok w,?_,by rw [ite_eq_left near]; exact ⟨w,rfl,vw⟩⟩
    straight [thunk.adrp_x16,p1,p1',p2,p2',p3,p3',window64]
    rw [limits _ _ (by decide) (by decide)]
    simp only [near,and_self,decide_true,ite_true,run,bind_ok,bind_tc_ok]
  · refine ⟨.Err (.Overflow (core.convert.num.FromI128I64.from d)),?_,by rw [ite_eq_right near]; exact ⟨_,rfl⟩⟩
    straight [thunk.adrp_x16,p1,p1',p2,p2',p3,p3',window64]
    rw [limits _ _ (by decide) (by decide)]
    simp only [near,decide_false,Bool.false_eq_true,ite_false]

theorem cut_small (x : Std.U64) (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x).val = x.val := by
  change (x.bv.setWidth 32).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt h

theorem none_left (file : Slice Std.U8) (e : Failure) : Three file file (.Err e) none := by simp [Three]

private theorem page_offset (f : Field) (h : f ≠ .adr) (p : Place) (t : Target) (w : Nat) (empty : f.read w = 0) :
    new ⟨.pageOffset,f⟩ p t w = (f.write w (t.rva % 4096)).toOption := by
  rw [plain _ _ _ _ (.inl h)]
  change (f.write w ((t.rva + f.read w) % 4096)).toOption = _
  rw [empty,Int.add_zero]

private theorem offset_empty (a t : Std.U64) (w : Nat) (empty : bits w 10 12 = 0) :
    new ⟨.pageOffset,.add⟩ (at_ a) (goal t) w = some (insert w 10 12 (t.val % 4096)) := by
  have rule := add_low w t.val t.val (by simp)
  rw [empty,Nat.cast_zero,Int.add_zero,Nat.add_zero] at rule
  exact (page_offset .add (by simp) _ _ _ (by rw [Field.read,empty]; rfl)).trans rule

theorem offset (a t : Std.U64) : new ⟨.pageOffset,.add⟩ (at_ a) (goal t) 0x91000210 =
    some (insert 0x91000210 10 12 (t.val % 4096)) := offset_empty a t _ (by decide)

/-- A template with 16 bits placed at bit 5. -/
theorem wide (w x : Std.U32) (small : x.val < 65536) (free : w.bv &&& 0x1fffe0#32 = 0#32) :
    ∃ y, x <<< 5#i32 = ok y ∧ Std.U32.wrapping_shl x (IScalar.hcast .U32 5#i32) = y ∧
      (w ||| y).val = w.val + x.val * 32 := by
  refine ⟨_,Straight.shl x 5#i32 (by decide),Straight.shlU32 x 5#i32 (by decide),?_⟩
  have small' : x.bv.toNat < 65536 := small
  change (w.bv ||| x.bv <<< 5).toNat = w.bv.toNat + x.bv.toNat * 32
  have apart : w.bv &&& x.bv <<< 5 = 0#32 := by
    have cut : x.bv = (x.bv.setWidth 16).setWidth 32 := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [cut]
    generalize x.bv.setWidth 16 = y
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have at_k := congrArg (fun b => b.getLsbD k) free
    rw [BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_setWidth]
    replace at_k : (w.bv.getLsbD k && (0x1fffe0#32).getLsbD k) = false := by
      rw [← BitVec.getLsbD_and]; exact at_k.trans (by simp)
    by_cases low : k < 5
    · simp [low]
    by_cases high : 21 ≤ k
    · rw [BitVec.getLsbD_of_ge y (k - 5) (by omega)]; simp
    · have one : (0x1fffe0#32).getLsbD k = true := by interval_cases k <;> decide
      rw [one,Bool.and_true] at at_k
      rw [at_k]; simp
  have shifted : (x.bv <<< 5).toNat = x.bv.toNat * 32 := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]; omega
  have sum := BitVec.toNat_add_of_and_eq_zero apart
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ apart,sum,shifted]

/-- `adrp x16, target; add x16, x16, #offset; br x16`. -/
theorem range_follows (file : Slice Std.U8) (a t : Std.U64) :
    ∃ r after, thunk.write_arm64_range file a t = ok (r,after) ∧ Three file after r (do
      let x ← new ⟨.page,.adr⟩ (at_ a) (goal t) 0x90000010
      let y ← new ⟨.pageOffset,.add⟩ (at_ a) (goal t) 0x91000210
      some (x,y,0xd61f0200)) := by
  obtain ⟨r,first,h⟩ := adrp_x16 a t
  have low : (t &&& 4095#u64).val = t.val % 4096 := mask64 t _ 12 rfl
  have cut : (UScalar.cast .U32 (t &&& 4095#u64)).val = t.val % 4096 := by
    rw [← low]; exact cut_small _ (by rw [low]; omega)
  obtain ⟨y,second,vy⟩ := patch_field 2432696848#u32 (UScalar.cast .U32 (t &&& 4095#u64)) 10#u32 12#u32 (.inl ⟨rfl,rfl⟩)
  rw [offset]
  cases is : new ⟨.page,.adr⟩ (at_ a) (goal t) 0x90000010 with
  | none =>
    rw [is] at h
    obtain ⟨e,rfl⟩ := h
    exact ⟨_,_,by follow [thunk.write_arm64_range,first],none_left _ _⟩
  | some w =>
    rw [is] at h
    obtain ⟨x,rfl,rfl⟩ := h
    obtain ⟨r,after,write,done⟩ := write_three file x y 3592356352#u32
    refine ⟨r,after,by follow [thunk.write_arm64_range,first,second,thunk.BR_X16,write],?_⟩
    rw [vy,cut] at done
    exact done

/-- `movz x16, #low; movk x16, #high, lsl #16; br x16`. -/
theorem absolute_follows (file : Slice Std.U8) (v : Std.U64) :
    ∃ r after, thunk.write_arm64_absolute file v = ok (r,after) ∧ Three file after r
      (if v.val < 2 ^ 32 then some (movz 16 (v.val % 65536),0xf2a00010 + v.val / 65536 * 32,0xd61f0200) else none) := by
  by_cases big : v > 4294967295#u64
  · have big' : v.val > 4294967295 := big
    rw [ite_eq_right (by omega)]
    exact ⟨_,_,by follow [thunk.write_arm64_absolute,big],none_left _ _⟩
  · have small : ¬v.val > 4294967295 := big
    rw [ite_eq_left (by omega)]
    have low : (UScalar.cast .U32 v).val = v.val := cut_small v (by omega)
    have half : ((UScalar.cast .U32 v) &&& 65535#u32).val = v.val % 65536 := by
      rw [← low]; exact mask32 _ _ 16 rfl
    obtain ⟨x,p1,p1',v1⟩ := wide 3531603984#u32 _ (by rw [half]; omega) (by decide)
    obtain ⟨h,p2,p2',v2⟩ := right32I (UScalar.cast .U32 v) 16#i32 (by decide)
    change h.val = (UScalar.cast .U32 v).val / 65536 at v2
    obtain ⟨y,p3,p3',v3⟩ := wide 4070572048#u32 h (by omega) (by decide)
    obtain ⟨r,after,write,done⟩ := write_three file (3531603984#u32 ||| x) (4070572048#u32 ||| y) 3592356352#u32
    refine ⟨r,after,by follow [thunk.write_arm64_absolute,big,p1,p1',p2,p2',p3,p3',thunk.BR_X16,write],?_⟩
    rw [v1,v3,v2,low,half] at done
    rw [show movz 16 (v.val % 65536) = 3531603984 + v.val % 65536 * 32 by rw [movz]; omega]
    exact done

/-- A signed distance in 32 bits, from the end of its field. -/
private theorem signed_rule (field : Nat) (t : Std.U64) (d : Int) (is : d = t.val - field - 4) :
    new ⟨.relative 4,.bytes 4 .signed⟩ {base := 0, field} (goal t) 0 =
      if -2147483648 ≤ d ∧ d < 2147483648 then some (low 32 d) else none := by
  have e : (Formula.relative 4).compute {base := 0, field} (goal t) (extend (8*4) 0) = .ok d := by
    rw [Formula.compute,show extend (8*4) 0 = 0 by decide]
    congr 1; simp only [goal]; omega
  rw [known (n := 4) e,fitted]
  have same : Fit.signed.holds (8*4) d = decide (-2147483648 ≤ d ∧ d < 2147483648) := by
    simp only [Fit.holds,decide_eq_decide]; omega
  rw [same]; simp only [decide_eq_true_eq,Nat.reduceMul]

private theorem limits (d l h : Std.I128) (hl : l.val = -2147483648) (hh : h.val = 2147483648) :
    decide (l.val ≤ d.val ∧ d.val < h.val) = decide (-2147483648 ≤ d.val ∧ d.val < 2147483648) := by rw [hl,hh]

/-- Fill four bytes of a five byte array. -/
theorem store (b : Std.Array Std.U8 5#usize) (p : Std.Usize) (v : Std.Array Std.U8 4#usize) (room : p.val ≤ 1) :
    ∃ (x : Std.Array Std.U8 4#usize) (back : core.result.Result (Std.Array Std.U8 4#usize) Failure → Slice Std.U8),
    output_field 4#usize (Array.to_slice b) p = ok (.Ok x,back) ∧
      word (Array.from_slice b (back (core.result.Result.Ok v))).val p.val 4 = Stub.unsigned v.val ∧
      ∀ i, i < p.val → (Array.from_slice b (back (core.result.Result.Ok v))).val[i]? = b.val[i]? := by
  have is : (Array.to_slice b).val = b.val := by simp [Array.to_slice]
  have five : b.val.length = 5 := by simp
  obtain ⟨x,back,run,_,_,put⟩ := inside 4#usize (n := 4) rfl (Array.to_slice b) p (by rw [is]; omega)
  have h := put v
  refine ⟨x,back,run,?_⟩
  rw [Array.from_slice_val b _ (h.length.trans ((congrArg _ is).trans five))]
  exact ⟨h.value,fun i low => (h.others i (.inl low)).trans (by rw [is])⟩

/-- `jmp body`, or `b body` for ARM64. -/
theorem jump_follows (arm : Bool) (a t : Std.U64) (ha : a.val < 2 ^ 63) (ht : t.val < 2 ^ 63) :
    ∃ r, thunk.jump arm a t = ok r ∧
      match if arm then new ⟨.relative 0,.branch26⟩ (at_ a) (goal t) 0x14000000
        else new ⟨.relative 4,.bytes 4 .signed⟩ {base := 0, field := a.val + 1} (goal t) 0 with
      | some v => ∃ b n, r = .Ok (b,n) ∧ if arm then n.val = 4 ∧ word b.val 0 4 = v
          else n.val = 5 ∧ b.val[0]? = some 0xe9#u8 ∧ word b.val 1 4 = v
      | none => ∃ e, r = .Err e := by
  have far : (UScalar.hcast .I64 (core.num.U64.wrapping_sub t a)).val = (t.val : Int) - a.val := by
    change ((t.bv - a.bv).setWidth 64).toInt = (t.bv.toNat : Int) - a.bv.toNat
    have ha : a.bv.toNat < 2 ^ 63 := ha
    have ht : t.bv.toNat < 2 ^ 63 := ht
    rw [BitVec.setWidth_eq,BitVec.toInt_eq_toNat_cond,BitVec.toNat_sub]
    split_ifs <;> omega
  generalize hd : UScalar.hcast .I64 (core.num.U64.wrapping_sub t a) = d at far
  cases arm
  · simp only [Bool.false_eq_true,ite_false]
    have wide : (core.convert.num.FromI128I64.from d).val = d.val := by simp
    obtain ⟨e,p1,p1',ve⟩ := minus _ 5#i128 (wide.trans far) (show _ = (5 : Int) from rfl) (by omega)
    rw [signed_rule (a.val + 1) t e.val (by push_cast; omega)]
    by_cases near : -2147483648 ≤ e.val ∧ e.val < 2147483648
    · obtain ⟨b,u,eb⟩ := Straight.result (Array.update_spec (Array.repeat 5#usize 0#u8) 0#usize 233#u8 (by simp))
      obtain ⟨x,back,run,put⟩ := store b 1#usize (core.num.U32.to_le_bytes (IScalar.hcast .U32 e)) (by decide)
      refine ⟨.Ok (Array.from_slice b (back (.Ok (core.num.U32.to_le_bytes (IScalar.hcast .U32 e)))),5#usize),?_,?_⟩
      · straight [thunk.jump,Bool.false_eq_true,hd,p1,p1',window]
        rw [limits e _ _ (by decide) (by decide)]
        follow [near,and_self,decide_true,u,Array.to_slice_mut,run]
      · rw [ite_eq_left near]
        refine ⟨_,_,rfl,rfl,?_,?_⟩
        · refine (put.2 0 (by decide)).trans ?_
          rw [eb]; simp
        · exact put.1.trans ((LeFields.value32 _).trans (cut32 e))
    · refine ⟨.Err (.Overflow e),?_,by rw [ite_eq_right near]; exact ⟨_,rfl⟩⟩
      straight [thunk.jump,Bool.false_eq_true,hd,p1,p1',window]
      rw [limits e _ _ (by decide) (by decide)]
      simp only [near,decide_false,Bool.false_eq_true,ite_false]
  · simp only [ite_true]
    have rule : new ⟨.relative 0,.branch26⟩ (at_ a) (goal t) 0x14000000 =
        if d.val % 4 = 0 ∧ -(2 ^ 27 : Nat) ≤ d.val ∧ d.val < (2 ^ 27 : Nat) then
          some (insert 0x14000000 0 26 (low 26 (d.val / 4))) else none := by
      rw [plain _ _ _ _ (.inl (by simp))]
      have e : (Formula.relative 0).compute (at_ a) (goal t) (Field.branch26.read 0x14000000) = .ok d.val := by
        rw [Formula.compute,show Field.branch26.read 0x14000000 = 0 by decide]
        congr 1; simp only [goal,at_]; omega
      rw [e]
      exact reach 0x14000000 0 26 (by decide) d.val d.val
        (Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)).symm (by omega)
    rw [rule]
    have test := remainder d
    by_cases aligned : d.val % 4 = 0
    swap
    · simp only [aligned,decide_false,Bool.not_false] at test
      refine ⟨.Err (.Misaligned d),by follow [thunk.jump,hd,test],?_⟩
      rw [ite_eq_right (fun h => aligned h.1)]; exact ⟨_,rfl⟩
    simp only [aligned,decide_true,Bool.not_true] at test
    have reachable := branch_fits d 28#u32 (l := 0) (n := 26) (.inl ⟨rfl,rfl,rfl⟩)
    by_cases fits : -(2 ^ (26 + 1) : Nat) ≤ d.val ∧ d.val < (2 ^ (26 + 1) : Nat)
    swap
    · refine ⟨.Err (.Overflow (core.convert.num.FromI128I64.from d)),
        by follow [thunk.jump,hd,test,Bool.false_eq_true,reachable,fits,decide_false],?_⟩
      rw [ite_eq_right (fun h => fits h.2)]; exact ⟨_,rfl⟩
    have shift := quarter d
    obtain ⟨w,patch,vw⟩ := patch_field 335544320#u32 (IScalar.hcast .U32 (⟨d.bv.sshiftRight 2⟩ : Std.I64)) 0#u32 26#u32
      (.inr (.inl ⟨rfl,rfl⟩))
    obtain ⟨x,back,run,put⟩ := store (Array.repeat 5#usize 0#u8) 0#usize (core.num.U32.to_le_bytes w) (by decide)
    refine ⟨.Ok (Array.from_slice (Array.repeat 5#usize 0#u8) (back (.Ok (core.num.U32.to_le_bytes w))),4#usize),
      by follow [thunk.jump,hd,test,Bool.false_eq_true,reachable,fits,and_self,decide_true,shift.1,shift.2.1,patch,
        Array.to_slice_mut,run],?_⟩
    rw [ite_eq_left ⟨aligned,fits⟩]
    refine ⟨_,_,rfl,rfl,put.1.trans ?_⟩
    rw [LeFields.value32,vw,cut32',shift.2.2]
    exact cut_insert _ _ _ (by decide)

/-- The branches that a thunk can extend, and the bits of their distance. -/
theorem branch_bits (t : Std.U16) : ∃ o, arm64.branch_bits t = ok o ∧
    match PeLink.Reloc.entry .microsoft .arm64 t.val with
    | .rule ⟨.relative 0,.branch26⟩ => o = some 28#u32
    | .rule ⟨.relative 0,.branch19⟩ => o = some 21#u32
    | .rule ⟨.relative 0,.branch14⟩ => o = some 16#u32
    | _ => o = none := by
  by_cases big : 17 < t.val
  · refine ⟨none,?_,?_⟩
    · unfold arm64.branch_bits
      split <;> first
        | rfl
        | exact absurd big (by decide)
    · obtain ⟨n,e⟩ : ∃ n, t.val = n + 18 := ⟨t.val - 18,by omega⟩
      rw [e]; rfl
  · have all : ∀ r : Fin 18, ∃ o, arm64.branch_bits ⟨BitVec.ofNat 16 r⟩ = ok o ∧
        match PeLink.Reloc.entry .microsoft .arm64 r with
        | .rule ⟨.relative 0,.branch26⟩ => o = some 28#u32
        | .rule ⟨.relative 0,.branch19⟩ => o = some 21#u32
        | .rule ⟨.relative 0,.branch14⟩ => o = some 16#u32
        | _ => o = none := by
      intro r; fin_cases r <;> exact ⟨_,rfl,rfl⟩
    have := all ⟨t.val,by omega⟩
    rw [← type_is t t.val rfl] at this
    exact this

/-- A branch reaches a distance exactly when its field can hold it. -/
theorem branch_offset_fits (d : Std.I64) (b : Std.U32) {l n : Nat} (shape : Branch b.val l n) :
    arm64.branch_offset_fits d b =
      ok (decide (d.val % 4 = 0 ∧ -(2 ^ (n + 1) : Nat) ≤ d.val ∧ d.val < (2 ^ (n + 1) : Nat))) := by
  have test := remainder d
  by_cases aligned : d.val % 4 = 0
  · simp only [aligned,decide_true,Bool.not_true,bne_eq_false_iff_eq] at test
    simp only [arm64.branch_offset_fits,lift,bind_ok,test,ite_true,branch_fits d b shape,aligned,true_and]
  · simp only [aligned,decide_false,Bool.not_false,bne_iff_ne] at test
    simp only [arm64.branch_offset_fits,lift,bind_ok,test,ite_false,aligned,false_and,decide_false]

#print axioms range_follows
#print axioms absolute_follows
#print axioms jump_follows
#print axioms branch_bits
#print axioms branch_offset_fits

end PeRelocThunk
