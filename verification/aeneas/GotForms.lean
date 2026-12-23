import Straight
import GotReach

/-! Which x86-64 instructions can stop loading an address from the GOT, for
each relocation type, by the bytes before the field. -/
open Aeneas Aeneas.Std Result bald_got_reach bald_got_reach.bald_x86_got_relax
set_option linter.unusedSimpArgs false

namespace Got.Forms

/-- The byte `k` before the offset `off`, if there is one. -/
def back (l : List Std.U8) (off k : Nat) : Option Nat := if k ≤ off then (l[off - k]?).map (·.val) else none

/-- A ModRM byte that addresses `[rip + disp32]`. -/
def Rip (m : Nat) : Prop := m / 64 = 0 ∧ m % 8 = 5

/-- `op r, r/m` for the eight ALU operations, and `test`. -/
def Alu (op : Nat) : Prop := op < 0x40 ∧ op % 8 = 3 ∨ op = 0x85

/-- A REX prefix, and its bit W. -/
def Rex (p : Option Nat) : Prop := ∃ b ∈ p, b / 16 = 4
def Wide (p : Option Nat) : Prop := ∃ b ∈ p, b / 8 % 2 = 1

instance (m : Nat) : Decidable (Rip m) := inferInstanceAs (Decidable (_ ∧ _))
instance (op : Nat) : Decidable (Alu op) := inferInstanceAs (Decidable (_ ∨ _))
instance (p : Option Nat) : Decidable (Rex p) := by unfold Rex; infer_instance
instance (p : Option Nat) : Decidable (Wide p) := by unfold Wide; infer_instance

/-- GOTPCRELX: an instruction without a prefix. Only GNU ld relaxes the ALU forms. -/
def plain (p : Option Nat) (op m : Nat) (lld : Bool) : GotUse :=
  if ¬ Rip m then .Slot
  else if op = 0xff then (if m / 8 = 2 then .RelaxCallToDirect else if m / 8 = 4 then .RelaxJumpToDirect else .Slot)
  else if Rex p then .Slot
  else if op = 0x8b ∧ p ≠ some 0x66 then .RelaxMov32ToLea
  else if Alu op ∧ lld = false then .RelaxAlu32ToImmediate else .Slot

/-- An instruction after a prefix that the relocation type promises. -/
def prefixed (wide : Prop) [Decidable wide] (op m : Nat) : GotUse :=
  if ¬ Rip m then .Slot
  else if op = 0x8b then (if wide then .RelaxMovToLea else .RelaxMov32ToLea)
  else if Alu op then (if wide then .RelaxAluToImmediate else .RelaxAlu32ToImmediate) else .Slot

/-- GOTPCREL promises nothing: a call, or a `mov` that is not 16-bit. -/
def legacy (p q : Option Nat) (op m : Nat) : GotUse :=
  if op = 0xff ∧ m = 0x15 then .RelaxCallToDirect
  else if ¬ (op = 0x8b ∧ Rip m) ∨ p = some 0x66 ∨ (Rex p ∧ q = some 0x66) then .Slot
  else if Rex p ∧ Wide p then .RelaxMovToLea else .RelaxMov32ToLea

/-- The use for each relocation type, by the bytes `p` and `q` before the opcode. -/
def form (rtype : Nat) (p q : Option Nat) (op m : Nat) (executable lld : Bool) : GotUse :=
  if rtype = 41 then plain p op m lld
  else if rtype = 42 then (if Rex p then prefixed (Wide p) op m else .Slot)
  else if rtype = 43 then (if q = some 0xd5 then prefixed (Wide p) op m else .Slot)
  else if rtype = 9 ∧ executable = true then legacy p q op m else .Slot

private theorem rip (m : Std.U8) : (m &&& 199#u8) = 5#u8 ↔ Rip m.val := by
  obtain ⟨b⟩ := m
  have all : ∀ b : BitVec 8, (b &&& 199#8) = 5#8 ↔ Rip b.toNat := by decide +kernel
  simp only [UScalar.eq_equiv_bv_eq]
  exact all b

private theorem bit (m : Std.U8) : (m &&& 8#u8) = 0#u8 ↔ ¬ m.val / 8 % 2 = 1 := by
  obtain ⟨b⟩ := m
  have all : ∀ b : BitVec 8, (b &&& 8#8) = 0#8 ↔ ¬ b.toNat / 8 % 2 = 1 := by decide +kernel
  simp only [UScalar.eq_equiv_bv_eq]
  exact all b

private theorem member (op : Std.U8) : ((op &&& 199#u8) = 3#u8 ∨ op = 133#u8) ↔ Alu op.val := by
  obtain ⟨b⟩ := op
  have all : ∀ b : BitVec 8, ((b &&& 199#8) = 3#8 ∨ b = 133#8) ↔ Alu b.toNat := by decide +kernel
  simp only [UScalar.eq_equiv_bv_eq]
  exact all b

theorem alu_exact (op : Std.U8) : alu op = ok (decide (Alu op.val)) := by
  unfold alu
  simp only [lift, bind_ok, bind_tc_ok, ← member]
  by_cases h : (op &&& 199#u8) = 3#u8 <;> simp only [h, ite_true, ite_false, true_or, false_or, decide_true]

/-- Read the byte `k` before the end. -/
private theorem last (s : Slice Std.U8) (n k : Std.Usize) (room : k.val ≤ s.val.length) (some_ : 0 < k.val)
    (is : n.val = s.val.length - k.val) :
    ∃ b : Std.U8, Slice.index_usize s n = ok b ∧ back s.val s.val.length k.val = some b.val := by
  refine ⟨s.val[n.val]'(by omega), ?_, ?_⟩
  · simp [Slice.index_usize, List.getElem?_eq_getElem (show n.val < s.val.length by omega)]
  · simp only [back, room, ite_true, ← is, List.getElem?_eq_getElem (show n.val < s.val.length by omega), Option.map_some]

private theorem lengths (s : Slice Std.U8) (k : Std.Usize) (room : k.val ≤ s.val.length) :
    ∃ n, (Slice.len s) - k = ok n ∧ Std.Usize.wrapping_sub (Slice.len s) k = n ∧ n.val = s.val.length - k.val :=
  Straight.minusSize (Slice.len s) k room

private theorem longer (s : Slice Std.U8) (k : Std.Usize) : (Slice.len s ≥ k) ↔ k.val ≤ s.val.length := Iff.rfl

private theorem ranged (b : Std.U8) : (if 64#u8 ≤ b then (if b ≤ 79#u8 then ok true else ok false) else ok false) =
    (ok (decide (b.val / 16 = 4)) : Result Bool) := by
  have low : (64#u8 : Std.U8).val = 64 := rfl
  have high : (79#u8 : Std.U8).val = 79 := rfl
  simp only [UScalar.le_equiv, low, high]
  by_cases l : 64 ≤ b.val <;> by_cases h : b.val ≤ 79 <;> simp [l, h] <;> omega

theorem after_rex_exact (s : Slice Std.U8) : after_rex s = ok (decide (Rex (back s.val s.val.length 1))) := by
  unfold after_rex
  by_cases one : 1 ≤ s.val.length
  · obtain ⟨n, r, w, is⟩ := lengths s 1#usize one
    obtain ⟨b, read, was⟩ := last s n 1#usize one (by decide) is
    have was : back s.val s.val.length 1 = some b.val := was
    simp only [(longer s 1#usize).mpr one, ite_true, r, w, read, bind_ok, bind_tc_ok, ranged, was]
    simp [Rex]
  · have none_ : back s.val s.val.length 1 = none := by simp [back, one]
    simp only [mt (longer s 1#usize).mp one, ite_false, none_]
    simp [Rex]

theorem classify_prefixed_exact (op m : Std.U8) (wide : Prop) [Decidable wide] :
    classify_prefixed op m (decide wide) = ok (prefixed wide op.val m.val) := by
  have load : op = 139#u8 ↔ op.val = 0x8b := UScalar.eq_equiv _ _
  unfold classify_prefixed prefixed
  simp only [lift, bind_ok, bind_tc_ok, bne_iff_ne, ne_eq, rip, load, alu_exact, decide_eq_true_eq]
  by_cases a : Rip m.val <;> by_cases b : op.val = 0x8b <;> by_cases c : Alu op.val <;> by_cases d : wide <;>
    simp [a, b, c, d]

theorem after_wide_rex_exact (s : Slice Std.U8) : after_wide_rex s =
    ok (decide (Rex (back s.val s.val.length 1) ∧ Wide (back s.val s.val.length 1))) := by
  unfold after_wide_rex
  by_cases one : 1 ≤ s.val.length
  · obtain ⟨n, r, w, is⟩ := lengths s 1#usize one
    obtain ⟨b, read, was⟩ := last s n 1#usize one (by decide) is
    have was : back s.val s.val.length 1 = some b.val := was
    have low : (72#u8 : Std.U8).val = 72 := rfl
    have high : (79#u8 : Std.U8).val = 79 := rfl
    simp only [(longer s 1#usize).mpr one, ite_true, r, w, read, bind_ok, bind_tc_ok, was, UScalar.le_equiv, low, high]
    by_cases l : 72 ≤ b.val <;> by_cases h : b.val ≤ 79 <;> simp [l, h, Rex, Wide] <;> omega
  · have none_ : back s.val s.val.length 1 = none := by simp [back, one]
    simp only [mt (longer s 1#usize).mp one, ite_false, none_]
    simp [Rex]

private theorem marked (b : Std.U8) (r : Result Bool) :
    (match b with
      | 102#uscalar => ok true
      | _ => r) = if b.val = 0x66 then ok true else r := by
  by_cases h : b = 102#u8
  · subst h; rfl
  · have h' : ¬ b.val = 0x66 := fun e => h ((UScalar.eq_equiv _ _).mpr e)
    rw [ite_eq_right h']
    split <;> first | rfl | contradiction

theorem word_sized_exact (s : Slice Std.U8) : word_sized s =
    ok (decide (back s.val s.val.length 1 = some 0x66 ∨
      (Rex (back s.val s.val.length 1) ∧ back s.val s.val.length 2 = some 0x66))) := by
  unfold word_sized
  by_cases one : 1 ≤ s.val.length
  · obtain ⟨n, r, w, is⟩ := lengths s 1#usize one
    obtain ⟨b, read, was⟩ := last s n 1#usize one (by decide) is
    have was : back s.val s.val.length 1 = some b.val := was
    simp only [(longer s 1#usize).mpr one, ite_true, r, w, read, bind_ok, bind_tc_ok, was]
    refine (marked b _).trans ?_
    by_cases first : b.val = 0x66
    · simp [first]
    by_cases two : 2 ≤ s.val.length
    · obtain ⟨n', r', w', is'⟩ := lengths s 2#usize two
      obtain ⟨c, read', was'⟩ := last s n' 2#usize two (by decide) is'
      have was' : back s.val s.val.length 2 = some c.val := was'
      have low : (64#u8 : Std.U8).val = 64 := rfl
      have high : (79#u8 : Std.U8).val = 79 := rfl
      have inner := marked c (ok false)
      simp only [(longer s 2#usize).mpr two, ite_true, ite_false, r', w', read', bind_ok, bind_tc_ok, was',
        first, UScalar.le_equiv, low, high]
      by_cases l : 64 ≤ b.val
      · by_cases h : b.val ≤ 79
        · have rex : b.val / 16 = 4 := by omega
          simp only [l, h, ite_true]
          refine inner.trans ?_
          by_cases k : c.val = 0x66 <;> simp [Rex, rex, first, k]
        · have rex : ¬ b.val / 16 = 4 := by omega
          simp [l, h, Rex, rex, first]
      · have rex : ¬ b.val / 16 = 4 := by omega
        simp [l, Rex, rex, first]
    · have none_ : back s.val s.val.length 2 = none := by simp [back, two]
      simp only [mt (longer s 2#usize).mp two, ite_false, none_, first]
      simp [first]
  · have none_ : back s.val s.val.length 1 = none := by simp [back, one]
    simp only [mt (longer s 1#usize).mp one, ite_false, none_]
    simp [Rex]

theorem classify_legacy_exact (s : Slice Std.U8) (op m : Std.U8) : classify_legacy s op m =
    ok (legacy (back s.val s.val.length 1) (back s.val s.val.length 2) op.val m.val) := by
  have load : op = 139#u8 ↔ op.val = 0x8b := UScalar.eq_equiv _ _
  have group : op = 255#u8 ↔ op.val = 0xff := UScalar.eq_equiv _ _
  have call : m = 21#u8 ↔ m.val = 0x15 := UScalar.eq_equiv _ _
  unfold classify_legacy legacy
  simp only [lift, bind_ok, bind_tc_ok, bne_iff_ne, ne_eq, rip, load, group, call, word_sized_exact, after_wide_rex_exact,
    decide_eq_true_eq]
  generalize back s.val s.val.length 1 = p
  generalize back s.val s.val.length 2 = q
  by_cases a : op.val = 0xff
  · by_cases b : m.val = 0x15 <;> simp [a, b]
  by_cases b : op.val = 0x8b <;> by_cases c : Rip m.val <;> simp [a, b, c]
  by_cases d : p = some 0x66 ∨ (Rex p ∧ q = some 0x66) <;> by_cases e : Rex p ∧ Wide p <;> simp [d, e]
  all_goals
    by_cases f : p = some 0x66 ∨ q = some 0x66 <;> simp [f]

private theorem lit (b : BitVec 8) : (UScalar.mk b : Std.U8).val = b.toNat := rfl

private theorem lit32 (b : BitVec 32) : (UScalar.mk b : Std.U32).val = b.toNat := rfl

theorem classify_plain_exact (s : Slice Std.U8) (op m : Std.U8) (lld : Bool) : classify_plain s op m lld =
    ok (plain (back s.val s.val.length 1) op.val m.val lld) := by
  have call : m = 21#u8 ↔ m.val = 0x15 := UScalar.eq_equiv _ _
  have jump : m = 37#u8 ↔ m.val = 0x25 := UScalar.eq_equiv _ _
  have small : m.val < 256 := m.hBounds
  unfold classify_plain plain
  simp only [lift, bind_ok, bind_tc_ok, bne_iff_ne, ne_eq, rip, call, jump, word_sized_exact, after_rex_exact, alu_exact,
    decide_eq_true_eq]
  generalize back s.val s.val.length 1 = p
  generalize back s.val s.val.length 2 = q
  by_cases r : Rip m.val
  swap
  · simp [r]
  have two : m.val / 8 = 2 ↔ m.val = 0x15 := by simp only [Rip] at r; omega
  have four : m.val / 8 = 4 ↔ m.val = 0x25 := by simp only [Rip] at r; omega
  simp only [r, not_true_eq_false, ite_false, two, four]
  split
  · have value := lit 255#8
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at value
    have other : ¬ Alu 255 := by decide
    by_cases a : m.val = 21
    · simp [a, value]
    by_cases b : m.val = 37
    · simp [b, value]
    by_cases c : Rex p
    · simp [a, b, c, value]
    simp only [a, b, c, value, other, ite_true, ite_false, ite_self]
    split
    · rename_i h; exact absurd h (by decide)
    · cases lld <;> rfl
  · rename_i h
    have h : ¬ op.val = 255 := fun e => h ((UScalar.eq_equiv _ _).mpr e)
    by_cases c : Rex p
    · simp [h, c]
    simp only [h, c, ite_false, false_and, or_false]
    split
    · have value := lit 139#8
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at value
      have other : ¬ Alu 139 := by decide
      by_cases d : p = some 102 <;> simp [d, value, other]
    · rename_i k
      have k : ¬ op.val = 139 := fun e => k ((UScalar.eq_equiv _ _).mpr e)
      by_cases e : Alu op.val <;> cases lld <;> simp [k, e]

/-- What the instruction's last bytes before a complete field say. -/
private theorem split (sec : Slice Std.U8) (off : Std.Usize) (room : off.val ≤ sec.val.length) :
    ∃ pre field, core.slice.Slice.split_at_checked sec off = ok (some (pre, field)) ∧
      pre.val = sec.val.take off.val ∧ field.val.length = sec.val.length - off.val := by
  have room' : off ≤ sec.length := room
  obtain ⟨⟨a, b⟩, run, _, rest, first, _⟩ := Straight.result (core.slice.Slice.split_at.spec sec off room')
  refine ⟨a, b, ?_, first, rest⟩
  simp only [core.slice.Slice.split_at_checked, room', ite_true, run, bind_ok, bind_tc_ok]

private theorem back_take (l : List Std.U8) (n off k : Nat) (le : off ≤ n) (some_ : 0 < k) :
    back (l.take n) off k = back l off k := by
  unfold back
  split
  · rw [List.getElem?_take_of_lt (by omega)]
  · rfl

private theorem back_shift (l : List Std.U8) (off j k : Nat) (le : j ≤ off) : back l (off - j) k = back l off (j + k) := by
  unfold back
  by_cases h : k ≤ off - j
  · rw [ite_eq_left h, ite_eq_left (by omega), show off - j - k = off - (j + k) by omega]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- The two bytes before the field, and those before them. -/
private theorem parts (s : Slice Std.U8) (two : 2 ≤ s.val.length) :
    ∃ (i j z : Std.Usize) (before : Slice Std.U8) (op m : Std.U8),
      (Slice.len s) - 2#usize = ok i ∧ Std.Usize.wrapping_sub (Slice.len s) 2#usize = i ∧ i - 0#usize = ok z ∧
      core.slice.index.SliceIndexRangeUsizeSlice.index {start := 0#usize, «end» := i} s = ok before ∧
      (Slice.len s) - 1#usize = ok j ∧ Std.Usize.wrapping_sub (Slice.len s) 1#usize = j ∧
      Slice.index_usize s j = ok m ∧ Slice.index_usize s i = ok op ∧
      back s.val s.val.length 2 = some op.val ∧ back s.val s.val.length 1 = some m.val ∧
      back before.val before.val.length 1 = back s.val s.val.length 3 ∧
      back before.val before.val.length 2 = back s.val s.val.length 4 := by
  obtain ⟨i, r, w, is⟩ := lengths s 2#usize two
  obtain ⟨j, r', w', is'⟩ := lengths s 1#usize (by change 1 ≤ _; omega)
  have is : i.val = s.val.length - 2 := is
  obtain ⟨op, read, was⟩ := last s i 2#usize two (by decide) is
  obtain ⟨m, read', was'⟩ := last s j 1#usize (by change 1 ≤ _; omega) (by decide) is'
  obtain ⟨z, rz, _, _⟩ := Straight.minusSize i 0#usize (Nat.zero_le _)
  have order : 0#usize ≤ i ∧ i ≤ s.length := ⟨Nat.zero_le _, by change i.val ≤ s.val.length; omega⟩
  have cut : ∃ before : Slice Std.U8, core.slice.index.SliceIndexRangeUsizeSlice.index {start := 0#usize, «end» := i} s =
      ok before ∧ before.val = s.val.take (s.val.length - 2) := by
    refine ⟨.from (s.val.slice 0 i.val) (by scalar_tac), ?_, by simp [List.slice, is]⟩
    simp only [core.slice.index.SliceIndexRangeUsizeSlice.index, order, and_self, ite_true]
    rfl
  obtain ⟨before, rb, vb⟩ := cut
  have size : before.val.length = s.val.length - 2 := by rw [vb, List.length_take]; omega
  refine ⟨i, j, z, before, op, m, r, w, rz, rb, r', w', read', read, was, was', ?_, ?_⟩
  · rw [size, vb, back_take _ _ _ _ (Nat.le_refl _) (by decide), back_shift _ _ _ _ two]
  · rw [size, vb, back_take _ _ _ _ (Nat.le_refl _) (by decide), back_shift _ _ _ _ two]

private theorem apx (b : Std.U8) (x : Result GotUse) :
    (match b with
      | 213#uscalar => x
      | _ => ok GotUse.Slot) = if b.val = 0xd5 then x else ok GotUse.Slot := by
  by_cases h : b = 213#u8
  · subst h; rfl
  · have h' : ¬ b.val = 0xd5 := fun e => h ((UScalar.eq_equiv _ _).mpr e)
    rw [ite_eq_right h']
    split <;> first | rfl | contradiction

private theorem flag (b : Std.U8) : (b &&& 8#u8 != 0#u8) = decide (Wide (some b.val)) := by
  rw [Bool.eq_iff_iff]
  simp [bit, Wide]

theorem prefixed_or_legacy_exact (rtype : Std.U32) (s : Slice Std.U8) (executable lld : Bool) (typed : rtype.val ≠ 41) :
    classify_prefixed_or_legacy rtype s executable = ok (if 2 ≤ s.val.length then
      form rtype.val (back s.val s.val.length 3) (back s.val s.val.length 4) ((back s.val s.val.length 2).getD 0)
        ((back s.val s.val.length 1).getD 0) executable lld else .Slot) := by
  unfold classify_prefixed_or_legacy
  by_cases two : 2 ≤ s.val.length
  swap
  · simp only [mt (longer s 2#usize).mp two, two, ite_false]
  obtain ⟨i, j, z, before, op, m, r1, w1, r2, r3, r4, w4, r5, r6, o, md, one, other⟩ := parts s two
  simp only [(longer s 2#usize).mpr two, two, ite_true, r1, w1, r2, r3, r4, w4, r5, r6, bind_ok, bind_tc_ok, o, md,
    Option.getD_some, ← one, ← other]
  clear r1 w1 r2 r3 r4 w4 r5 r6 o md one other
  split
  · -- REX_GOTPCRELX
    by_cases some_ : 1 ≤ before.val.length
    · obtain ⟨n, r, w, is⟩ := lengths before 1#usize some_
      obtain ⟨b, read, was⟩ := last before n 1#usize some_ (by decide) is
      have was : back before.val before.val.length 1 = some b.val := was
      have low : (64#u8 : Std.U8).val = 64 := rfl
      have high : (79#u8 : Std.U8).val = 79 := rfl
      have rex : Rex (some b.val) ↔ 64 ≤ b.val ∧ b.val ≤ 79 := by simp only [Rex, Option.mem_some_iff, exists_eq_left']; omega
      simp only [(longer before 1#usize).mpr some_, ite_true, r, w, read, bind_ok, bind_tc_ok, was,
        core.ops.bit.BitAndSharedU8.bitand, lift, flag, classify_prefixed_exact, UScalar.le_equiv, low, high]
      by_cases l : 64 ≤ b.val <;> by_cases h : b.val ≤ 79 <;> simp [l, h, form, rex, lit32]
    · have none_ : back before.val before.val.length 1 = none := by simp [back, some_]
      simp only [mt (longer before 1#usize).mp some_, ite_false, none_]
      simp [form, Rex, lit32]
  · -- CODE_4_GOTPCRELX
    by_cases some_ : 2 ≤ before.val.length
    · obtain ⟨n, r, w, is⟩ := lengths before 2#usize some_
      obtain ⟨n', r', w', is'⟩ := lengths before 1#usize (by change 1 ≤ _; omega)
      obtain ⟨b, read, was⟩ := last before n 2#usize some_ (by decide) is
      obtain ⟨c, read', was'⟩ := last before n' 1#usize (by change 1 ≤ _; omega) (by decide) is'
      have was : back before.val before.val.length 2 = some b.val := was
      have was' : back before.val before.val.length 1 = some c.val := was'
      simp only [(longer before 2#usize).mpr some_, ite_true, r, w, read, bind_ok, bind_tc_ok, was, was']
      refine (apx b _).trans ?_
      simp only [r', w', read', bind_ok, bind_tc_ok, core.ops.bit.BitAndSharedU8.bitand, lift, flag, classify_prefixed_exact]
      by_cases h : b.val = 0xd5 <;> simp [h, form, lit32]
    · have none_ : back before.val before.val.length 2 = none := by simp [back, some_]
      simp only [mt (longer before 2#usize).mp some_, ite_false, none_]
      simp [form, lit32]
  · -- GOTPCREL
    rw [classify_legacy_exact]
    cases executable <;> simp [form, lit32]
  · rename_i a b c
    have a : ¬ rtype.val = 42 := fun e => a ((UScalar.eq_equiv _ _).mpr e)
    have b : ¬ rtype.val = 43 := fun e => b ((UScalar.eq_equiv _ _).mpr e)
    have c : ¬ rtype.val = 9 := fun e => c ((UScalar.eq_equiv _ _).mpr e)
    simp [form, typed, a, b, c]

/-- The classifier's answer for any section, offset and relocation: the field
    must be complete, follow two bytes of its section and have addend -4. -/
theorem classify_exact (rtype : Std.U32) (sec : Slice Std.U8) (offset : Std.U64) (addend : Std.I64)
    (executable lld : Bool) : classify_gotpcrel_for rtype sec offset addend executable lld =
    ok (if addend.val = -4 ∧ 2 ≤ offset.val ∧ offset.val + 4 ≤ sec.val.length then
      form rtype.val (back sec.val offset.val 3) (back sec.val offset.val 4) ((back sec.val offset.val 2).getD 0)
        ((back sec.val offset.val 1).getD 0) executable lld else .Slot) := by
  have minus : addend = (-4)#i64 ↔ addend.val = -4 := by
    rw [IScalar.eq_equiv]; exact Iff.rfl
  have most : sec.val.length ≤ Std.Usize.max := sec.property
  unfold classify_gotpcrel_for
  by_cases a : addend.val = -4
  swap
  · simp [bne_iff_ne, minus, a]
  obtain ⟨r, run, fine, wrong⟩ := Straight.result
    (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec offset)
  simp only [bne_iff_ne, ne_eq, minus, a, not_true_eq_false, ite_false, run, bind_ok, bind_tc_ok, true_and]
  by_cases small : offset.val ≤ Std.Usize.max
  swap
  · rw [wrong (by omega)]
    simp only
    rw [ite_eq_right (by omega)]
  obtain ⟨off, rfl, same⟩ := fine small
  simp only
  rw [← same]
  by_cases room : off.val ≤ sec.val.length
  swap
  · have no : ¬ off ≤ sec.length := room
    simp only [core.slice.Slice.split_at_checked, no, ite_false, bind_ok, bind_tc_ok]
    rw [ite_eq_right (by omega)]
  obtain ⟨pre, field, cut, first, rest⟩ := split sec off room
  have size : pre.val.length = off.val := by rw [first, List.length_take]; omega
  have four : Slice.len field < 4#usize ↔ ¬ off.val + 4 ≤ sec.val.length := by
    change field.val.length < 4 ↔ _
    omega
  simp only [cut, uncurry, bind_ok, bind_tc_ok, four]
  by_cases whole : off.val + 4 ≤ sec.val.length
  swap
  · simp [whole]
  have look : ∀ k, 0 < k → back pre.val pre.val.length k = back sec.val off.val k := by
    intro k some_
    rw [size, first, back_take _ _ _ _ (Nat.le_refl _) some_]
  have look' : ∀ k, 0 < k → back pre.val off.val k = back sec.val off.val k := fun k some_ => size ▸ look k some_
  have kind : rtype = bald_elf_types.R_X86_64_GOTPCRELX ↔ rtype.val = 41 := by
    rw [bald_elf_types.R_X86_64_GOTPCRELX]; exact UScalar.eq_equiv _ _
  simp only [whole, not_true_eq_false, ite_false, and_true, kind]
  by_cases typed : rtype.val = 41
  swap
  · simp only [typed, not_false_eq_true, ite_true, prefixed_or_legacy_exact rtype pre executable lld typed,
      size, look' 1 (by decide), look' 2 (by decide), look' 3 (by decide), look' 4 (by decide)]
  simp only [typed, not_true_eq_false, ite_false]
  by_cases two : 2 ≤ off.val
  swap
  · have no : ¬ Slice.len pre ≥ 2#usize := by rw [longer, size]; exact two
    simp only [no, two, ite_false]
  have yes : Slice.len pre ≥ 2#usize := by rw [longer, size]; exact two
  obtain ⟨i, j, z, before, op, m, r1, w1, r2, r3, r4, w4, r5, r6, o, md, one, other⟩ := parts pre (by omega)
  simp only [yes, two, ite_true, r1, w1, r2, r3, r4, w4, r5, r6, bind_ok, bind_tc_ok, classify_plain_exact, one,
    ← look 1 (by decide), ← look 2 (by decide), ← look 3 (by decide), ← look 4 (by decide), o, md, Option.getD_some]
  simp [form]

#print axioms classify_exact

end Got.Forms
