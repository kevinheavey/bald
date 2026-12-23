import LebUnsigned

/-! The signed LEB128 reader. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_binary_read
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- `v` with the sign of its last digit `b`, the one after `k` others. -/
def extended (v : BitVec 64) (b : Std.U8) (k : Nat) : BitVec 64 :=
  if k < 9 ∧ 64 ≤ b.val % 128 then v ||| (BitVec.ofNat 64 (2 ^ 64 - 1) <<< (7 * (k + 1))) else v

private theorem sleb_body (bytes : Slice Std.U8) (p : Std.Usize) (v : Std.I64) (k : Nat) (hk : k < 10) (h : p.val < bytes.val.length) :
    leb128.read_sleb128_loop.body bytes (shifts k) p v =
      if k = 9 ∧ bytes.val[p.val].val % 128 ≠ 0 ∧ bytes.val[p.val].val % 128 ≠ 127 then ok (done (.Err .Overflow,after p))
      else if bytes.val[p.val].val < 128 then
        ok (done (.Ok ⟨extended (joined v.bv bytes.val[p.val] k) bytes.val[p.val] k⟩,after p))
      else ok (cont (shifts (k + 1),after p,⟨joined v.bv bytes.val[p.val] k⟩)) := by
  obtain ⟨read,-⟩ := byte_at bytes p h
  generalize bytes.val[p.val] = b at read
  have sv := shift_val k hk
  have small : 0 ≤ (shift k).val ∧ (shift k).toNat < 64 := by
    refine ⟨by omega,?_⟩
    change (shift k).val.toNat < 64
    omega
  have amount : (shift k).toNat = 7 * k := by change (shift k).val.toNat = _; omega
  have nine : (shift k = 63#i32) ↔ k = 9 := by
    rw [IScalar.eq_equiv,sv]; simp; omega
  have ends := high_bit b
  have sign : (b &&& 64#u8 != 0#u8) = decide (64 ≤ b.val % 128) := by
    have all : ∀ b : BitVec 8, (b &&& 64#8 = 0#8) ↔ ¬ 64 ≤ b.toNat % 128 := by decide +kernel
    have : (b &&& 64#u8 = 0#u8) ↔ ¬ 64 ≤ b.val % 128 := by rw [UScalar.eq_equiv_bv_eq]; exact all b.bv
    by_cases c : 64 ≤ b.val % 128 <;> simp [bne,this,c]
  obtain ⟨d,dv⟩ : ∃ d : Std.I64, d = ⟨BitVec.ofNat 64 (b.val % 128)⟩ := ⟨_,rfl⟩
  have wide : I64.Insts.CoreConvertFromU8.from (b &&& 127#u8) = ok d := by
    rw [dv]
    unfold I64.Insts.CoreConvertFromU8.from
    exact congrArg (fun x : BitVec 64 => ok (⟨x⟩ : Std.I64)) (widen b)
  have same (n : Nat) (small : n < 128) (i : Std.I64) (is : i.bv = BitVec.ofNat 64 n) : (d != i) = decide (b.val % 128 ≠ n) := by
    have : d = i ↔ b.val % 128 = n := by
      rw [IScalar.eq_equiv_bv_eq,dv]
      change BitVec.ofNat 64 _ = i.bv ↔ _
      rw [is,← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
      omega
    by_cases c : b.val % 128 = n <;> simp [bne,this,c]
  have none_ := same 0 (by decide) 0#i64 rfl
  have all_ := same 127 (by decide) 127#i64 rfl
  have go : d <<< shift k = ok ⟨BitVec.ofNat 64 (b.val % 128) <<< (7 * k)⟩ := by
    refine (Straight.sal d _ (t := .I64) small).trans ?_
    rw [dv,amount]
  have go' : Std.I64.wrapping_shl d (IScalar.hcast .U32 (shift k)) = ⟨BitVec.ofNat 64 (b.val % 128) <<< (7 * k)⟩ := by
    refine (Straight.shlI64 d _ small).trans ?_
    rw [dv,amount]
  obtain ⟨c,add,wadd,cv⟩ : ∃ c : Std.I32, shift k + 7#i32 = ok c ∧ Std.I32.wrapping_add (shift k) 7#i32 = c ∧ c.val = 7 * (k + 1) := by
    have seven : (7#i32 : Std.I32).val = 7 := rfl
    have max : IScalar.max .I32 = 2 ^ 31 - 1 := by simp [IScalar.max_def]
    have min : IScalar.min .I32 = -2 ^ 31 := by simp [IScalar.min_def]
    have add := Straight.addI (shift k) 7#i32 (by rw [sv,seven,min]; omega) (by rw [sv,seven,max]; omega)
    have bits : HAdd.hAdd (α := BitVec 32) (β := BitVec 32) (γ := BitVec 32) (shift k).bv (7#i32 : Std.I32).bv = BitVec.ofNat 32 (7 * (k + 1)) := (BitVec.ofNat_add _ _).symm
    have add := add.trans (congrArg (fun x : BitVec 32 => ok (⟨x⟩ : Std.I32)) bits)
    exact ⟨_,add,IScalar.eq_equiv_bv_eq _ _ |>.mpr bits,(i32_val _ (by omega)).trans (by simp)⟩
  have below : c < 64#i32 ↔ k < 9 := by
    rw [IScalar.lt_equiv,cv]; simp; omega
  have fill (low : k < 9) : (-1)#i64 <<< c = ok ⟨BitVec.ofNat 64 (2 ^ 64 - 1) <<< (7 * (k + 1))⟩ ∧
      Std.I64.wrapping_shl (-1)#i64 (IScalar.hcast .U32 c) = ⟨BitVec.ofNat 64 (2 ^ 64 - 1) <<< (7 * (k + 1))⟩ := by
    have n : c.toNat = 7 * (k + 1) := by change c.val.toNat = _; omega
    have small : 0 ≤ c.val ∧ c.toNat < 64 := ⟨by omega,by omega⟩
    exact ⟨(Straight.sal _ _ (t := .I64) small).trans (by rw [n]; rfl),(Straight.shlI64 _ _ small).trans (by rw [n]; rfl)⟩
  have or (x y : BitVec 64) : ((⟨x⟩ : Std.I64) ||| ⟨y⟩) = ⟨x ||| y⟩ := rfl
  have or' : (v ||| (⟨BitVec.ofNat 64 (b.val % 128) <<< (7 * k)⟩ : Std.I64)) = ⟨joined v.bv b k⟩ := rfl
  unfold leb128.read_sleb128_loop.body
  refine (Straight.pass (next_shift k hk) _).trans ?_
  refine (Straight.pass read _).trans ?_
  refine (Straight.pass rfl _).trans ?_
  simp only [bind_ok,lift,nine,wide,none_,all_,go,go',or',ends,add,wadd,below,sign,decide_eq_true_eq]
  by_cases n : k = 9
  · have : ¬ k < 9 := by omega
    by_cases o : b.val % 128 = 0 <;> by_cases u : b.val % 128 = 127 <;> by_cases e : b.val < 128 <;>
      simp [n,o,u,e,extended]
  · have low : k < 9 := by omega
    by_cases e : b.val < 128 <;> by_cases s : 64 ≤ b.val % 128 <;>
      simp [n,low,e,s,extended,(fill low).1,(fill low).2,or]

def signed : core.result.Result Std.I64 leb128.Leb128Error → Outcome
  | .Ok v => .number v.val
  | .Err e => .failure e

/-- The number that 64 bits hold, from any natural number that is equal to it modulo 2^64. -/
private theorem as_signed (n t : Nat) (z : Int) (is : (n : Int) = z + t * 2 ^ 64) (lo : -2 ^ 63 ≤ z) (hi : z < 2 ^ 63) :
    (⟨BitVec.ofNat 64 n⟩ : Std.I64).val = z := by
  change (BitVec.ofNat 64 n).toInt = z
  rw [BitVec.toInt_eq_toNat_bmod,BitVec.toNat_ofNat,Int.bmod_def]
  split <;> omega

private theorem last_digit {l : Bytes} {k : Nat} (h : k < l.length) :
    number true (l.take (k + 1)) = value (l.take (k + 1)) - if 64 ≤ l[k].val % 128 then (2 : Int) ^ (7 * (k + 1)) else 0 := by
  have last : (l.take (k + 1)).getLast? = some l[k] := by rw [List.take_succ_eq_append_getElem h,List.getLast?_concat]
  have len : (l.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
  simp only [number,last,len,Option.elim,true_and]
  rw [show (128 : Int) = 2 ^ 7 from rfl,← pow_mul]

private theorem top {l : Bytes} (h : 9 < l.length) :
    value (l.take 10) = value (l.take 9) + l[9].val % 128 * 2 ^ 63 ∧ value (l.take 9) < 2 ^ 63 ∧ l[9].val % 128 < 128 :=
  ⟨by rw [value_take l 9 h]; rfl,take_small l 9,Nat.mod_lt _ (by decide)⟩

private theorem signed_fits {l : Bytes} {k : Nat} (h : k < l.length) (small : k < 10) :
    fits true (number true (l.take (k + 1))) ↔ ¬ (k = 9 ∧ l[k].val % 128 ≠ 0 ∧ l[k].val % 128 ≠ 127) := by
  rw [last_digit h]
  simp only [fits,ite_true]
  by_cases n : k = 9
  · subst n
    obtain ⟨a,b,c⟩ := top h
    rw [show 9 + 1 = 10 from rfl,a]
    split <;> omega
  · have : (2 : Nat) ^ (7 * (k + 1)) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    have := take_small l (k + 1)
    have cast : (2 : Int) ^ (7 * (k + 1)) = ((2 ^ (7 * (k + 1)) : Nat) : Int) := by push_cast; rfl
    rw [cast]
    generalize 2 ^ (7 * (k + 1)) = m at *
    split <;> omega

/-- The bits that the reader returns for the digits up to the last one. -/
private theorem extended_value {l : Bytes} {k : Nat} (h : k < l.length) (small : k < 10) (fit : fits true (number true (l.take (k + 1)))) :
    (⟨extended (BitVec.ofNat 64 (value (l.take (k + 1)))) l[k] k⟩ : Std.I64).val = number true (l.take (k + 1)) := by
  have over := (signed_fits h small).mp fit
  rw [last_digit h] at fit ⊢
  simp only [fits,ite_true] at fit
  unfold extended
  by_cases n : k = 9
  · subst n
    obtain ⟨a,b,c⟩ := top h
    rw [show 9 + 1 = 10 from rfl,a] at *
    rw [ite_eq_right (by omega)]
    by_cases s : 64 ≤ l[9].val % 128
    · rw [ite_eq_left s] at fit ⊢
      exact as_signed _ 64 _ (by omega) (by omega) (by omega)
    · rw [ite_eq_right s] at fit ⊢
      exact as_signed _ 0 _ (by omega) (by omega) (by omega)
  · by_cases s : 64 ≤ l[k].val % 128
    · rw [ite_eq_left ⟨by omega,s⟩,join _ _ _ (take_small l (k + 1))]
      rw [ite_eq_left s] at fit ⊢
      refine as_signed _ (2 ^ (7 * (k + 1))) _ ?_ fit.1 fit.2
      push_cast
      ring
    · rw [ite_eq_right (by omega)]
      rw [ite_eq_right s] at fit ⊢
      exact as_signed _ 0 _ (by omega) fit.1 fit.2

private theorem signed_from_digit (bytes : Slice Std.U8) (p : Nat) (left k : Nat) (count : left + k = 9) (q : Std.Usize) (v : Std.I64)
    (at_ : q.val = p + k) (o : Open (bytes.val.drop p) k) (is : v.bv = BitVec.ofNat 64 (value ((bytes.val.drop p).take k))) :
    ∃ r q', leb128.read_sleb128_loop (shifts k) bytes q v = ok (r,q') ∧ Right true bytes p (signed r) q' := by
  have len : (bytes.val.drop p).length = bytes.val.length - p := by simp
  rcases Nat.lt_or_ge q.val bytes.val.length with h | h
  · have lk : k < (bytes.val.drop p).length := by omega
    have body := sleb_body bytes q v k (by omega) h
    have same : bytes.val[q.val] = (bytes.val.drop p)[k] := by simp [at_]
    have step := (byte_at bytes q h).2
    rw [same,joined_value lk is] at body
    have fit := signed_fits lk (by omega)
    by_cases over : k = 9 ∧ (bytes.val.drop p)[k].val % 128 ≠ 0 ∧ (bytes.val.drop p)[k].val % 128 ≠ 127
    · rw [ite_eq_left over] at body
      refine ⟨_,_,by unfold leb128.read_sleb128_loop; rw [loop.eq_def]; simp only [body,bind_ok]; rfl,by omega,?_⟩
      obtain rfl := over.1
      rw [step,at_,show p + 9 + 1 - p = 10 by omega]
      by_cases e : (bytes.val.drop p)[9].val < 128
      · rw [decoded_end o lk (by omega) e,ite_eq_right (by rw [fit]; exact fun n => n over)]; rfl
      · rw [decoded_long o lk (by omega),ite_eq_right (by rw [fit]; exact fun n => n over)]; rfl
    rw [ite_eq_right over] at body
    have fit := fit.mpr over
    by_cases e : (bytes.val.drop p)[k].val < 128
    · rw [ite_eq_left e] at body
      refine ⟨_,_,by unfold leb128.read_sleb128_loop; rw [loop.eq_def]; simp only [body,bind_ok]; rfl,by omega,?_⟩
      rw [step,at_,show p + k + 1 - p = k + 1 by omega,decoded_end o lk (by omega) e,ite_eq_left fit]
      exact congrArg (fun n => (Outcome.number n,k + 1)) (extended_value lk (by omega) fit).symm
    rw [ite_eq_right e] at body
    have more := o.next lk (by omega)
    cases left with
    | succ left =>
      obtain ⟨r,q',run,right⟩ := signed_from_digit bytes p left (k + 1) (by omega) (after q)
        ⟨BitVec.ofNat 64 (value ((bytes.val.drop p).take (k + 1)))⟩ (by omega) more rfl
      refine ⟨r,q',?_,right⟩
      rw [← run]
      unfold leb128.read_sleb128_loop
      rw [loop.eq_def]
      simp only [body,bind_ok]
    | zero =>
      obtain rfl : k = 9 := by omega
      refine ⟨.Err .TooLong,after q,?_,by omega,?_⟩
      · unfold leb128.read_sleb128_loop
        rw [loop.eq_def]
        simp only [body,bind_ok]
        rw [loop.eq_def]
        simp only [show leb128.read_sleb128_loop.body bytes (shifts (9 + 1)) (after q) _ = ok (done (.Err .TooLong,after q)) from
          Straight.pass no_shift _,bind_ok]
      · rw [step,at_,show p + 9 + 1 - p = 10 by omega,decoded_long o lk (by omega),ite_eq_left fit]
        rfl
  · refine ⟨.Err .Truncated,q,?_,by omega,?_⟩
    · unfold leb128.read_sleb128_loop
      rw [loop.eq_def]
      have body : leb128.read_sleb128_loop.body bytes (shifts k) q v = ok (done (.Err .Truncated,q)) := by
        unfold leb128.read_sleb128_loop.body
        refine (Straight.pass (next_shift k (by omega)) _).trans ?_
        refine (Straight.pass (no_byte bytes q h) _).trans ?_
        refine (Straight.pass rfl _).trans ?_
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      simp only [body,bind_ok]
    · have full : (bytes.val.drop p).length = k := by have := o.1; omega
      rw [decoded_short (by rw [full]; exact o) (by omega),full,at_,Nat.add_sub_cancel_left]
      rfl

/-- Shifting a digit up and back down copies its top bit into the sign. -/
private theorem only_digit (b : Std.U8) (small : b.val < 128) :
    (core.convert.num.FromI64I8.from ⟨(b.bv <<< 1).sshiftRight 1⟩).val = b.val - if 64 ≤ b.val then (128 : Int) else 0 := by
  have all : ∀ b : BitVec 8, b.toNat < 128 → ((b <<< 1).sshiftRight 1).toInt = b.toNat - if 64 ≤ b.toNat then (128 : Int) else 0 := by
    decide +kernel
  rw [core.convert.num.FromI64I8.from_val_eq]
  exact all b.bv small

private theorem up (b : Std.U8) : b <<< 1#i32 = ok ⟨b.bv <<< 1⟩ ∧ Std.U8.wrapping_shl b (IScalar.hcast .U32 1#i32) = ⟨b.bv <<< 1⟩ :=
  ⟨Straight.shl b 1#i32 (t := .U8) (by decide),rfl⟩

private theorem down (b : Std.I8) : b >>> 1#i32 = ok ⟨b.bv.sshiftRight 1⟩ ∧
    Std.I8.wrapping_shr b (IScalar.hcast .U32 1#i32) = ⟨b.bv.sshiftRight 1⟩ :=
  ⟨Straight.sar b 1#i32 (t := .I8) (by decide),rfl⟩

/-- The signed reader accepts every encoding of up to ten bytes whose number fits, however padded, and nothing else. It
stops after the last byte of the number, or after the byte that shows that there is none. -/
theorem read_sleb128_decodes (bytes : Slice Std.U8) (p : Std.Usize) :
    ∃ r q, leb128.read_sleb128 bytes p = ok (r,q) ∧ Right true bytes p.val (signed r) q := by
  have len : (bytes.val.drop p.val).length = bytes.val.length - p.val := by simp
  rcases Nat.lt_or_ge p.val bytes.val.length with h | h
  · obtain ⟨read,step⟩ := byte_at bytes p h
    have lk : 0 < (bytes.val.drop p.val).length := by omega
    have same : bytes.val[p.val] = (bytes.val.drop p.val)[0] := by simp
    have start : Open (bytes.val.drop p.val) 0 := ⟨by omega,by omega⟩
    rw [same] at read
    generalize digit : (bytes.val.drop p.val)[0] = b at read
    have ends := high_bit b
    by_cases e : b.val < 128
    · refine ⟨.Ok (core.convert.num.FromI64I8.from ⟨(b.bv <<< 1).sshiftRight 1⟩),after p,?_,by omega,?_⟩
      · unfold leb128.read_sleb128
        refine (Straight.pass read _).trans ?_
        refine (Straight.pass rfl _).trans ?_
        refine (Straight.pass rfl _).trans ?_
        refine (ite_eq_left (ends.mpr e)).trans ?_
        first
          | refine (Straight.pass (up b).1 _).trans ?_
          | refine (Straight.pass (congrArg ok (up b).2) _).trans ?_
        refine (Straight.pass rfl _).trans ?_
        first
          | refine (Straight.pass (down ⟨b.bv <<< 1⟩).1 _).trans ?_
          | refine (Straight.pass (congrArg ok (down ⟨b.bv <<< 1⟩).2) _).trans ?_
        exact Straight.pass rfl _
      · rw [step,show p.val + 1 - p.val = 0 + 1 by omega,decoded_end start lk (by omega) (by rw [digit]; exact e),
          ite_eq_left ((signed_fits lk (by omega)).mpr (by omega)),last_digit lk,value_take _ 0 lk,digit]
        have is := only_digit b e
        simp only [signed]
        rw [is,Nat.mod_eq_of_lt e]
        simp [value]
    · have bits := widen b
      obtain ⟨r,q,run,right⟩ := signed_from_digit bytes p.val 8 1 rfl (after p) ⟨BitVec.ofNat 64 (b.val % 128)⟩ step
        (start.next lk (by rw [digit]; omega)) (by rw [value_take _ 0 lk,digit]; simp [value])
      refine ⟨r,q,?_,right⟩
      unfold leb128.read_sleb128
      refine (Straight.pass read _).trans ?_
      refine (Straight.pass rfl _).trans ?_
      refine (Straight.pass rfl _).trans ?_
      refine (ite_eq_right (fun z => e (ends.mp z))).trans ?_
      refine (Straight.pass rfl _).trans ?_
      refine (Straight.pass (x := (⟨BitVec.ofNat 64 (b.val % 128)⟩ : Std.I64)) (r := I64.Insts.CoreConvertFromU8.from (b &&& 127#u8)) (by
        unfold I64.Insts.CoreConvertFromU8.from
        exact congrArg (fun x : BitVec 64 => ok (⟨x⟩ : Std.I64)) bits) _).trans ?_
      refine (Straight.pass rfl _).trans ?_
      exact (Straight.pass (first_shifts 1 7#i32 (by decide) rfl) _).trans run
  · refine ⟨.Err .Truncated,p,?_,by omega,?_⟩
    · unfold leb128.read_sleb128
      refine (Straight.pass (no_byte bytes p h) _).trans ?_
      refine (Straight.pass rfl _).trans ?_
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · have full : (bytes.val.drop p.val).length = 0 := by omega
      rw [decoded_short (by rw [full]; exact ⟨by omega,by omega⟩) (by omega),full,Nat.sub_self]
      rfl

#print axioms read_sleb128_decodes
end bald_binary_read
