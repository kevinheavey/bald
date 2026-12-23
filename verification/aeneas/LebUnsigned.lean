import LebRead

/-! The unsigned LEB128 readers. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_binary_read
set_option linter.unusedSimpArgs false

private theorem uleb_body (bytes : Slice Std.U8) (p : Std.Usize) (v : Std.U64) (k : Nat) (hk : k < 10) (h : p.val < bytes.val.length) :
    leb128.read_uleb128_loop.body bytes (shifts k) p v =
      if k = 9 ∧ 1 < bytes.val[p.val].val % 128 then ok (done (.Err .Overflow,after p))
      else if bytes.val[p.val].val < 128 then ok (done (.Ok ⟨joined v.bv bytes.val[p.val] k⟩,after p))
      else ok (cont (shifts (k + 1),after p,⟨joined v.bv bytes.val[p.val] k⟩)) := by
  obtain ⟨read,-⟩ := byte_at bytes p h
  generalize bytes.val[p.val] = b at read
  have big := widen b
  have sv := shift_val k hk
  have small : 0 ≤ (shift k).val ∧ (shift k).toNat < 64 := by
    refine ⟨by omega,?_⟩
    change (shift k).val.toNat < 64
    omega
  have amount : (shift k).toNat = 7 * k := by change (shift k).val.toNat = _; omega
  have nine : (shift k = 63#i32) ↔ k = 9 := by
    rw [IScalar.eq_equiv,sv]; simp; omega
  have ends := high_bit b
  unfold leb128.read_uleb128_loop.body
  refine (Straight.pass (next_shift k hk) _).trans ?_
  refine (Straight.pass read _).trans ?_
  refine (Straight.pass rfl _).trans ?_
  obtain ⟨d,dv⟩ : ∃ d : Std.U64, d = ⟨BitVec.ofNat 64 (b.val % 128)⟩ := ⟨_,rfl⟩
  have wide : core.convert.num.FromU64U8.from (b &&& 127#u8) = d := by
    rw [dv]; exact (UScalar.eq_equiv_bv_eq _ _).mpr big
  have over : d > 1#u64 ↔ 1 < b.val % 128 := by
    rw [← wide,← low_bits]; simp
  have go : d <<< shift k = ok ⟨BitVec.ofNat 64 (b.val % 128) <<< (7 * k)⟩ := by
    refine (Straight.shl d _ (t := .U64) small).trans ?_
    rw [dv,amount]
  have go' : Std.U64.wrapping_shl d (IScalar.hcast .U32 (shift k)) = ⟨BitVec.ofNat 64 (b.val % 128) <<< (7 * k)⟩ := by
    refine (Straight.shlU64 d _ small).trans ?_
    rw [dv,amount]
  have or : (v ||| (⟨BitVec.ofNat 64 (b.val % 128) <<< (7 * k)⟩ : Std.U64)) = ⟨joined v.bv b k⟩ := rfl
  simp only [bind_ok,lift,nine,wide,over,go,go',ends,or]
  by_cases n : k = 9 <;> by_cases o : 1 < b.val % 128 <;> by_cases e : b.val < 128 <;> simp [n,o,e]

def unsigned : core.result.Result Std.U64 leb128.Leb128Error → Outcome
  | .Ok v => .number v.val
  | .Err e => .failure e

/-- The reader's answer `r` and new position `q` are right for the bytes from `p`. -/
def Right (signed : Bool) (bytes : Slice Std.U8) (p : Nat) (r : Outcome) (q : Std.Usize) : Prop :=
  p ≤ q.val ∧ decoded signed (bytes.val.drop p) = (r,q.val - p)

theorem Open.next {l : Bytes} {k : Nat} (o : Open l k) (h : k < l.length) (b : 128 ≤ l[k].val) : Open l (k + 1) :=
  ⟨h,fun i hi small => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp small with s | rfl
    · exact o.2 i hi s
    · exact b⟩

theorem take_small (l : Bytes) (k : Nat) : value (l.take k) < 2 ^ (7 * k) := by
  refine Nat.lt_of_lt_of_le (value_lt _) ?_
  rw [show (128 : Nat) = 2 ^ 7 from rfl,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by simp))

/-- The value that the reader holds after one more digit. -/
theorem joined_value {l : Bytes} {k : Nat} (h : k < l.length) {v : BitVec 64} (is : v = BitVec.ofNat 64 (value (l.take k))) :
    joined v l[k] k = BitVec.ofNat 64 (value (l.take (k + 1))) := by
  rw [joined,is,join _ _ _ (take_small l k),value_take l k h,show (128 : Nat) ^ k = 2 ^ (7 * k) by rw [Nat.pow_mul]]

private theorem unsigned_fits {l : Bytes} {k : Nat} (h : k < l.length) (small : k < 10) :
    fits false (number false (l.take (k + 1))) ↔ ¬ (k = 9 ∧ 1 < l[k].val % 128) := by
  have a := take_small l k
  have b := value_take l k h
  have digit := Nat.mod_lt l[k].val (by decide : 0 < 128)
  rw [show (128 : Nat) ^ k = 2 ^ (7 * k) by rw [Nat.pow_mul]] at b
  simp only [fits,number,Bool.false_eq_true,false_and,ite_false]
  by_cases n : k = 9
  · subst n; omega
  · have : 2 ^ (7 * (k + 1)) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    have := take_small l (k + 1)
    omega

private theorem from_digit (bytes : Slice Std.U8) (p : Nat) (left k : Nat) (count : left + k = 9) (q : Std.Usize) (v : Std.U64)
    (at_ : q.val = p + k) (o : Open (bytes.val.drop p) k) (is : v.bv = BitVec.ofNat 64 (value ((bytes.val.drop p).take k))) :
    ∃ r q', leb128.read_uleb128_loop (shifts k) bytes q v = ok (r,q') ∧ Right false bytes p (unsigned r) q' := by
  have len : (bytes.val.drop p).length = bytes.val.length - p := by simp
  rcases Nat.lt_or_ge q.val bytes.val.length with h | h
  · have lk : k < (bytes.val.drop p).length := by omega
    have body := uleb_body bytes q v k (by omega) h
    have same : bytes.val[q.val] = (bytes.val.drop p)[k] := by simp [at_]
    have step := (byte_at bytes q h).2
    rw [same,joined_value lk is] at body
    have fit := unsigned_fits lk (by omega)
    by_cases over : k = 9 ∧ 1 < (bytes.val.drop p)[k].val % 128
    · rw [ite_eq_left over] at body
      refine ⟨_,_,by unfold leb128.read_uleb128_loop; rw [loop.eq_def]; simp only [body,bind_ok]; rfl,by omega,?_⟩
      obtain rfl := over.1
      rw [step,at_,show p + 9 + 1 - p = 10 by omega]
      by_cases e : (bytes.val.drop p)[9].val < 128
      · rw [decoded_end o lk (by omega) e,ite_eq_right (by rw [fit]; exact fun n => n over)]; rfl
      · rw [decoded_long o lk (by omega),ite_eq_right (by rw [fit]; exact fun n => n over)]; rfl
    rw [ite_eq_right over] at body
    have fit := fit.mpr over
    by_cases e : (bytes.val.drop p)[k].val < 128
    · rw [ite_eq_left e] at body
      refine ⟨_,_,by unfold leb128.read_uleb128_loop; rw [loop.eq_def]; simp only [body,bind_ok]; rfl,by omega,?_⟩
      rw [step,at_,show p + k + 1 - p = k + 1 by omega,decoded_end o lk (by omega) e,ite_eq_left fit]
      simp only [fits,number,Bool.false_eq_true,false_and,ite_false,Int.sub_zero] at fit ⊢
      congr 2
      change _ = ((BitVec.ofNat 64 _).toNat : Int)
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_right e] at body
    have more := o.next lk (by omega)
    cases left with
    | succ left =>
      obtain ⟨r,q',run,right⟩ := from_digit bytes p left (k + 1) (by omega) (after q)
        ⟨BitVec.ofNat 64 (value ((bytes.val.drop p).take (k + 1)))⟩ (by omega) more rfl
      refine ⟨r,q',?_,right⟩
      rw [← run]
      unfold leb128.read_uleb128_loop
      rw [loop.eq_def]
      simp only [body,bind_ok]
    | zero =>
      obtain rfl : k = 9 := by omega
      refine ⟨.Err .TooLong,after q,?_,by omega,?_⟩
      · unfold leb128.read_uleb128_loop
        rw [loop.eq_def]
        simp only [body,bind_ok]
        rw [loop.eq_def]
        simp only [show leb128.read_uleb128_loop.body bytes (shifts (9 + 1)) (after q) _ = ok (done (.Err .TooLong,after q)) from
          Straight.pass no_shift _,bind_ok]
      · rw [step,at_,show p + 9 + 1 - p = 10 by omega,decoded_long o lk (by omega),ite_eq_left fit]
        rfl
  · refine ⟨.Err .Truncated,q,?_,by omega,?_⟩
    · unfold leb128.read_uleb128_loop
      rw [loop.eq_def]
      have body : leb128.read_uleb128_loop.body bytes (shifts k) q v = ok (done (.Err .Truncated,q)) := by
        unfold leb128.read_uleb128_loop.body
        refine (Straight.pass (next_shift k (by omega)) _).trans ?_
        refine (Straight.pass (no_byte bytes q h) _).trans ?_
        refine (Straight.pass rfl _).trans ?_
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      simp only [body,bind_ok]
    · have full : (bytes.val.drop p).length = k := by have := o.1; omega
      rw [decoded_short (by rw [full]; exact o) (by omega),full,at_,Nat.add_sub_cancel_left]
      rfl

/-- The reader accepts every encoding of up to ten bytes whose number fits, however padded, and nothing else. It stops
after the last byte of the number, or after the byte that shows that there is none. -/
theorem read_uleb128_decodes (bytes : Slice Std.U8) (p : Std.Usize) :
    ∃ r q, leb128.read_uleb128 bytes p = ok (r,q) ∧ Right false bytes p.val (unsigned r) q := by
  obtain ⟨r,q,run,right⟩ := from_digit bytes p.val 9 0 rfl p 0#u64 rfl ⟨by simp,by simp⟩ (by simp [value])
  refine ⟨r,q,?_,right⟩
  unfold leb128.read_uleb128
  refine (Straight.pass rfl _).trans ?_
  exact (Straight.pass (first_shifts 0 0#i32 (by decide) rfl) _).trans run

#print axioms read_uleb128_decodes
end bald_binary_read
