import LinkBytes
import BinaryWrite

/-! A ULEB128 rewritten in place: every byte of the field is used, bits past
its end are dropped, and the result says whether any were. The field holds
the padded spelling that the reference linkers define. -/
open Aeneas Aeneas.Std Result ControlFlow bald_binary_write
namespace UlebField
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false

/-- Seven bits per byte, lowest first. -/
def decode : List Std.U8 → Nat
  | [] => 0
  | b :: bs => b.val % 128 + 128 * decode bs

/-- Every byte but the last has the continuation bit. -/
def Continued (bs : List Std.U8) : Prop :=
  ∀ i (h : i < bs.length), 128 ≤ bs[i].val ↔ i + 1 < bs.length

private def group (v : Nat) (more : Bool) : Std.U8 := ⟨BitVec.ofNat 8 (v % 128 + if more then 128 else 0)⟩

private theorem group_val (v : Nat) (more : Bool) : (group v more).val = v % 128 + if more then 128 else 0 :=
  Nat.mod_eq_of_lt (show _ < 256 by split <;> omega)

private def digits : Nat → Nat → List Std.U8
  | 0, _ => []
  | n + 1, v => group v (decide (0 < n)) :: digits n (v / 128)

private theorem digits_length (n v : Nat) : (digits n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [digits,List.length_cons,ih]

private theorem digits_continued (n v : Nat) : Continued (digits n v) := by
  induction n generalizing v with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro i h
    cases i with
    | zero =>
      simp only [digits,List.getElem_cons_zero,group_val,List.length_cons,digits_length]
      by_cases p : 0 < n <;> simp only [p,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false] <;> omega
    | succ i =>
      simp only [digits,List.length_cons] at h
      have := ih (v / 128) i (by omega)
      simp only [digits,List.getElem_cons_succ,List.length_cons]
      omega

private theorem digits_decode (n v : Nat) : decode (digits n v) = v % 2 ^ (7 * n) := by
  induction n generalizing v with
  | zero => simp [digits,decode,Nat.mod_one]
  | succ n ih =>
    have low : (group v (decide (0 < n))).val % 128 = v % 128 := by
      rw [group_val]
      split <;> omega
    rw [digits,decode,ih,low,Nat.mul_succ,Nat.add_comm (7 * n) 7,Nat.pow_add]
    exact (Nat.mod_mul (a := 128) ..).symm

private theorem digits_padded (n v : Nat) :
    (digits n v).map LinkBytes.raw = CoreLink.padded n (v % 2 ^ (7 * n)) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    have low : v % 2 ^ (7 * (n + 1)) % 128 = v % 128 :=
      Nat.mod_mod_of_dvd _ (by rw [Nat.mul_succ,Nat.pow_add]; exact Nat.dvd_mul_left ..)
    have high : v % 2 ^ (7 * (n + 1)) / 128 = v / 128 % 2 ^ (7 * n) := by
      rw [Nat.mul_succ,Nat.add_comm (7 * n) 7,Nat.pow_add]
      exact Nat.mod_mul_right_div_self ..
    cases n with
    | zero =>
      simp only [digits,List.map_cons,List.map_nil,CoreLink.padded]
      rw [LinkBytes.raw_ofNat _ (v % 2 ^ (7 * (0 + 1))) (by rw [group_val]; simp)]
    | succ n =>
      rw [digits,List.map_cons,ih,CoreLink.padded,low,high]
      rw [LinkBytes.raw_ofNat _ (v % 128 + 128) (by rw [group_val]; simp)]

abbrev Index := core.iter.adapters.enumerate.Enumerate (core.slice.iter.IterMut Std.U8)

private theorem mask : ∀ b : BitVec 8, (b ||| 128#8).toNat = b.toNat % 128 + 128 := by decide

private theorem low (v : Std.U64) : UScalar.cast .U8 (v &&& 127#u64) = group v.val false := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq,group_val,UScalar.val_and]
  have := Nat.and_two_pow_sub_one_eq_mod v.val 7
  change v.val &&& 127 = _ at this
  change (v.val &&& 127) % 256 = _
  rw [this]
  exact Nat.mod_eq_of_lt (by omega)

private theorem high (v : Nat) : group v false ||| 128#u8 = group v true := by
  apply UScalar.eq_of_val_eq
  refine (mask (group v false).bv).trans ?_
  change (group v false).val % 128 + 128 = _
  rw [group_val,group_val]
  simp

private theorem shifted (v : Std.U64) (n : Nat) : (⟨v.bv >>> n⟩ : Std.U64).val = v.val / 2 ^ n := by
  change (v.bv >>> n).toNat = _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  rfl

private theorem next (s : Slice Std.U8) (i j : Std.Usize) (h : i.val < s.val.length) (inc : j.val = i.val + 1) :
    ∃ x back, core.iter.adapters.enumerate.IteratorEnumerate.next_mut
        (core.iter.traits.iterator.IteratorSliceIterMut Std.U8) (⟨⟨s,i.val⟩,i⟩ : Index) =
      ok (some (i,x),⟨⟨s,j.val⟩,j⟩,back) ∧ ∀ (later : Index) k b, back later (some (k,b)) =
        { later with iter := { later.iter with slice := later.iter.slice.setAtNat i.val b } } := by
  obtain ⟨k,run,_,kv⟩ := Straight.plusSize i 1#usize (by
    have := j.hBounds
    scalar_tac)
  obtain rfl : k = j := UScalar.eq_of_val_eq (kv.trans inc.symm)
  simp [core.iter.adapters.enumerate.IteratorEnumerate.next_mut,core.slice.iter.IteratorIterMut.next,h,run,inc]

private theorem stop (s : Slice Std.U8) (i : Std.Usize) (h : ¬ i.val < s.val.length) :
    ∃ back, core.iter.adapters.enumerate.IteratorEnumerate.next_mut
        (core.iter.traits.iterator.IteratorSliceIterMut Std.U8) (⟨⟨s,i.val⟩,i⟩ : Index) =
      ok (none,⟨⟨s,i.val⟩,i⟩,back) ∧ ∀ later, back later none = later := by
  simp [core.iter.adapters.enumerate.IteratorEnumerate.next_mut,core.slice.iter.IteratorIterMut.next,h]

private theorem fill (len : Std.Usize) (n : Nat) : ∀ (s : Slice Std.U8) (i : Std.Usize) (back : Index → Index)
    (v : Std.U64), s.val.length = len.val → i.val + n = len.val →
    ∃ t : Slice Std.U8, write_uleb128_fixed_loop ⟨⟨s,i.val⟩,i⟩ back v len = ok (back ⟨⟨t,len.val⟩,len⟩) ∧
      t.val = s.val.take i.val ++ digits n v.val := by
  induction n with
  | zero =>
    intro s i back v size at_end
    obtain rfl : i = len := UScalar.eq_of_val_eq (by omega)
    obtain ⟨b,none,keep⟩ := stop s i (by omega)
    refine ⟨s,?_,by rw [digits,List.append_nil,List.take_of_length_le (by omega)]⟩
    rw [write_uleb128_fixed_loop,loop.eq_def]
    simp only [write_uleb128_fixed_loop.body,none,bind_ok,uncurry,keep]
  | succ n ih =>
    intro s i back v size rest
    obtain ⟨j,run,wrap,jv⟩ := Straight.plusSize i 1#usize (by
      have := len.hBounds
      scalar_tac)
    have jv : j.val = i.val + 1 := jv
    obtain ⟨x,put,step,set⟩ := next s i j (by omega) jv
    let byte := group v.val (decide (0 < n))
    obtain ⟨t,done,data⟩ := ih s j (fun e => back { e with iter := { e.iter with
      slice := e.iter.slice.setAtNat i.val byte } }) ⟨v.bv >>> (7#i32 : Std.I32).toNat⟩ size (by omega)
    refine ⟨t.setAtNat i.val byte,?_,?_⟩
    · rw [write_uleb128_fixed_loop,loop.eq_def]
      have body : write_uleb128_fixed_loop.body len ⟨⟨s,i.val⟩,i⟩ back v = ok (cont (⟨⟨s,j.val⟩,j⟩,
          (fun e => back { e with iter := { e.iter with slice := e.iter.slice.setAtNat i.val byte } }),
          ⟨v.bv >>> (7#i32 : Std.I32).toNat⟩)) := by
        simp only [write_uleb128_fixed_loop.body,step,bind_ok,uncurry,set]
        by_cases more : 0 < n
        · have lt : j < len := by scalar_tac
          straight [run,wrap,lt,low,high,ite_true]
          simp only [byte,more,decide_true]
        · have ge : ¬ j < len := by scalar_tac
          straight [run,wrap,ge,low,ite_false]
          simp only [byte,more,decide_false]
      simp only [body,bind_ok]
      exact done
    · have rest7 : (⟨v.bv >>> (7#i32 : Std.I32).toNat⟩ : Std.U64).val = v.val / 128 := shifted v 7
      rw [Slice.setAtNat,Slice.from_val,data,rest7,jv,List.take_succ_eq_append_getElem (by omega),digits,List.append_assoc,
        List.set_append_right _ _ (by rw [List.length_take]; omega)]
      have at_i : i.val - (s.val.take i.val).length = 0 := by rw [List.length_take]; omega
      rw [at_i]
      rfl

theorem write_uleb128_fixed_field (field : Slice Std.U8) (v : Std.U64) (room : 7 * field.length ≤ Std.Usize.max) :
    ∃ r : Slice Std.U8, write_uleb128_fixed field v = ok (decide (v.val < 2 ^ (7 * field.length)),r) ∧
      r.val.map LinkBytes.raw = CoreLink.padded field.length (v.val % 2 ^ (7 * field.length)) ∧
      r.val.length = field.val.length ∧ Continued r.val ∧ decode r.val = v.val % 2 ^ (7 * field.length) := by
  obtain ⟨t,done,data⟩ := fill (Slice.len field) field.length field 0#usize (fun e => e) v rfl (Nat.zero_add _)
  rw [show (0#usize).val = 0 from rfl,List.take_zero,List.nil_append] at data
  refine ⟨t,?_,by rw [data,digits_padded],by rw [data,digits_length],data ▸ digits_continued _ _,by rw [data,digits_decode]⟩
  obtain ⟨bits,times,wrap,bv⟩ := Straight.timesSize 7#usize (Slice.len field) room
  have bv : bits.val = 7 * field.length := bv
  simp only [write_uleb128_fixed,core.slice.Slice.iter_mut,
    core.iter.traits.iterator.Iterator.enumerate.trait_default_mut,bind_ok,uncurry]
  have fits : ∀ m : Nat, m < 64 → ((⟨v.bv >>> m⟩ : Std.U64) = 0#u64 ↔ v.val < 2 ^ m) := by
    intro m _
    rw [UScalar.eq_equiv,shifted,show (0#u64).val = 0 from rfl,Nat.div_eq_zero_iff_lt (Nat.two_pow_pos m)]
  have shr : v >>> bits = ok ⟨v.bv >>> bits.val⟩ ∨ ¬ bits.val < 64 := by
    by_cases h : bits.val < 64
    · left
      change UScalar.shiftRight v bits.val = _
      simp only [UScalar.shiftRight,UScalarTy.U64_numBits_eq,h,ite_true]
      rfl
    · exact .inr h
  have wshr : bits.val < 64 → Std.U64.wrapping_shr v (UScalar.cast .U32 bits) = ⟨v.bv >>> bits.val⟩ := by
    intro h
    have same : (UScalar.cast .U32 bits).val = bits.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))
    apply (UScalar.eq_equiv_bv_eq _ _).mpr
    change v.bv.ushiftRight ((UScalar.cast .U32 bits).val % 64) = _
    rw [same,Nat.mod_eq_of_lt h]
    rfl
  change write_uleb128_fixed_loop ⟨⟨field,0⟩,0#usize⟩ (fun e => e) v (Slice.len field) = _ at done
  by_cases wide : 64 ≤ 7 * field.length
  · have big : bits ≥ 64#usize := by
      change 64 ≤ bits.val
      omega
    have all : v.val < 2 ^ (7 * field.length) := Nat.lt_of_lt_of_le v.hBounds (Nat.pow_le_pow_right (by decide) wide)
    simp only [lift,times,wrap,bind_ok,big,ite_true,done,all,decide_true]
  · have small : ¬ bits ≥ 64#usize := by
      change ¬ 64 ≤ bits.val
      omega
    have lt : bits.val < 64 := by omega
    have exact := fits bits.val lt
    have shr := shr.resolve_right (not_not.mpr lt)
    simp only [lift,times,wrap,bind_ok,small,ite_false,shr,wshr lt,done]
    rw [← bv]
    simp only [exact]

#print axioms write_uleb128_fixed_field

end UlebField
