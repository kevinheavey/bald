import Straight
import GotForms
import GotRange

/-! The rewrite from a load through the GOT to an immediate operand keeps the
instruction's operation, width and register, for each kind of prefix. -/
open Aeneas Aeneas.Std Result bald_got_reach bald_got_reach.bald_x86_got_relax Got.Forms Got.Range
set_option linter.unusedSimpArgs false

namespace Got.Rewrite

/-- The operations that read a register and a memory operand or an immediate.
    `arith n` is the ALU operation `n`, in the processor's own numbering. -/
inductive Op where
  | mov | test | arith (n : Nat)
  deriving DecidableEq

structure Insn where
  op : Op
  wide : Prop
  register : Nat

/-- Bits W, R and B of a prefix. REX2 has the high bits of R and B in 6 and 4. -/
def W (q : Prefix) (p : Nat) : Prop := q ≠ .None ∧ p / 8 % 2 = 1
def R (q : Prefix) (p : Nat) : Nat :=
  match q with | .None => 0 | .Rex => p / 4 % 2 * 8 | .Rex2 => p / 4 % 2 * 8 + p / 64 % 2 * 16
def B (q : Prefix) (p : Nat) : Nat :=
  match q with | .None => 0 | .Rex => p % 2 * 8 | .Rex2 => p % 2 * 8 + p / 16 % 2 * 16

/-- The byte is this kind of prefix. A REX2 payload with bit 7 selects another opcode map. -/
def Shaped (q : Prefix) (p : Nat) : Prop :=
  match q with | .None => True | .Rex => p / 16 = 4 | .Rex2 => p < 128

/-- `op r, [rip + disp32]`. -/
def loads (op : Nat) : Option Op :=
  if op = 0x8b then some .mov else if op = 0x85 then some .test
  else if op < 0x40 ∧ op % 8 = 3 then some (.arith (op / 8)) else none

def Loads (q : Prefix) (p op m : Nat) (i : Insn) : Prop :=
  Shaped q p ∧ loads op = some i.op ∧ m / 64 = 0 ∧ m % 8 = 5 ∧ (i.wide ↔ W q p) ∧ i.register = m / 8 % 8 + R q p

/-- `op r, imm32`: the operation is partly in the ModRM byte, whose mode names a register. -/
def immediate (op group : Nat) : Option Op :=
  if op = 0xc7 then (if group = 0 then some .mov else none)
  else if op = 0xf7 then (if group = 0 then some .test else none)
  else if op = 0x81 then some (.arith group) else none

def Immediate (q : Prefix) (p op m : Nat) (i : Insn) : Prop :=
  Shaped q p ∧ immediate op (m / 8 % 8) = some i.op ∧ m / 64 = 3 ∧ (i.wide ↔ W q p) ∧ i.register = m % 8 + B q p

/-- The classifier's name for the operation at each width. -/
def Named (kind : GotUse) (i : Insn) : Prop :=
  match kind with
  | .RelaxMovToLea => i.op = .mov ∧ i.wide
  | .RelaxMov32ToLea => i.op = .mov ∧ ¬ i.wide
  | .RelaxAluToImmediate => i.op ≠ .mov ∧ i.wide
  | .RelaxAlu32ToImmediate => i.op ≠ .mov ∧ ¬ i.wide
  | _ => False

/-- The kinds with an immediate form. -/
def Operand (kind : GotUse) : Prop :=
  kind = .RelaxMovToLea ∨ kind = .RelaxMov32ToLea ∨ kind = .RelaxAluToImmediate ∨ kind = .RelaxAlu32ToImmediate

/-- What the classifier accepts is such a load. For REX2 the relocation
    type vouches for the opcode map, and without a prefix no byte does. -/
theorem classified (rtype : Nat) (q : Prefix) (p r : Option Nat) (op m : Nat) (executable lld : Bool)
    (typed : promise rtype = some q) (operand : Operand (form rtype p r op m executable lld))
    (map : q = .Rex2 → ∀ b ∈ p, b < 128) (there : q ≠ .None → p ≠ none) :
    ∃ i, Loads q (p.getD 0) op m i ∧ Named (form rtype p r op m executable lld) i := by
  have odd : ¬ Alu 0xff := by decide
  have alu : ∀ op, Alu op → op ≠ 0x8b ∧ ∃ o, loads op = some o ∧ o ≠ .mov := by
    intro op h
    refine ⟨by rintro rfl; revert h; decide, ?_⟩
    by_cases t : op = 0x85
    · exact ⟨.test, by simp [loads, t], by simp⟩
    · have low : op < 0x40 ∧ op % 8 = 3 := by simpa [Alu, t] using h
      exact ⟨.arith (op / 8), by simp [loads, low, t, show ¬ op = 0x8b by omega], by simp⟩
  by_cases a : rtype = 41
  · -- GOTPCRELX
    have : q = Prefix.None := by simpa [promise, a, eq_comm] using typed
    subst this
    simp only [form, a, ite_true, plain] at operand ⊢
    by_cases m5 : Rip m
    swap
    · simp [Operand, m5] at operand
    by_cases group : op = 0xff
    · by_cases x : m / 8 = 2 <;> by_cases y : m / 8 = 4 <;> simp [Operand, m5, group, x, y] at operand
    by_cases r : Rex p
    · simp [Operand, m5, group, r] at operand
    by_cases mov : op = 0x8b ∧ p ≠ some 0x66
    · exact ⟨⟨.mov, False, m / 8 % 8⟩, ⟨trivial, by simp [loads, mov.1], m5.1, m5.2, by simp [W], rfl⟩,
        by simp [m5, group, r, mov, Named]⟩
    by_cases ar : Alu op ∧ lld = false
    · obtain ⟨-, o, is, no⟩ := alu op ar.1
      refine ⟨⟨o, False, m / 8 % 8⟩, ⟨trivial, is, m5.1, m5.2, by simp [W], rfl⟩, ?_⟩
      simp only [m5, group, r, mov, ar, not_true_eq_false, ite_false, ite_true, and_self, Named, not_false_eq_true, and_true]
      exact no
    · simp [Operand, m5, group, r, mov, ar] at operand
  · -- A prefix the relocation type names
    have both : ∃ b, p = some b ∧ Shaped q b ∧ q ≠ .None ∧
        form rtype p r op m executable lld = prefixed (Wide p) op m := by
      by_cases b42 : rtype = 42
      · have : q = Prefix.Rex := by simpa [promise, a, b42, eq_comm] using typed
        subst this
        by_cases x : Rex p
        · obtain ⟨b, is, sh⟩ := x
          have is : p = some b := is
          exact ⟨b, is, sh, by simp, by simp [form, a, b42, is, Rex, sh]⟩
        · simp [Operand, form, a, b42, x] at operand
      by_cases b43 : rtype = 43
      · have : q = Prefix.Rex2 := by simpa [promise, a, b42, b43, eq_comm] using typed
        subst this
        by_cases x : r = some 0xd5
        · cases hp : p with
          | none => exact absurd hp (there (by simp))
          | some b => exact ⟨b, rfl, map rfl b hp, by simp, by simp [form, a, b42, b43, x]⟩
        · simp [Operand, form, a, b42, b43, x] at operand
      · simp [promise, a, b42, b43] at typed
    obtain ⟨b, rfl, shape, some_, is⟩ := both
    rw [is] at operand ⊢
    have wide : W q b ↔ Wide (some b) := by simp [W, Wide, some_]
    unfold prefixed at operand ⊢
    by_cases m5 : Rip m
    swap
    · simp [Operand, m5] at operand
    by_cases mov : op = 0x8b
    · refine ⟨⟨.mov, W q b, m / 8 % 8 + R q b⟩, ⟨shape, by simp [loads, mov], m5.1, m5.2, Iff.rfl, rfl⟩, ?_⟩
      by_cases w : Wide (some b) <;> simp [m5, mov, w, wide, Named]
    by_cases ar : Alu op
    · obtain ⟨-, o, is, no⟩ := alu op ar
      refine ⟨⟨o, W q b, m / 8 % 8 + R q b⟩, ⟨shape, is, m5.1, m5.2, Iff.rfl, rfl⟩, ?_⟩
      by_cases w : Wide (some b) <;> simp [m5, mov, ar, w, wide, Named, no]
    · simp [Operand, m5, mov, ar] at operand

/-- Moving the register from the ModRM byte's middle field to its last one. -/
def swapped (q : Prefix) (p : Std.U8) : Std.U8 :=
  match q with
  | .None => p
  | .Rex => (p &&& 72#u8) ||| (⟨p.bv >>> 2⟩ &&& 1#u8)
  | .Rex2 => (p &&& 8#u8) ||| (⟨p.bv >>> 2⟩ &&& 16#u8) ||| (⟨p.bv >>> 2⟩ &&& 1#u8)

private theorem swaps (q : Prefix) (p : Std.U8) (shape : Shaped q p.val) :
    Shaped q (swapped q p).val ∧ (W q (swapped q p).val ↔ W q p.val) ∧ B q (swapped q p).val = R q p.val := by
  obtain ⟨b⟩ := p
  cases q
  · exact ⟨trivial, Iff.rfl, rfl⟩
  · have all : ∀ b : BitVec 8, b.toNat / 16 = 4 → let c := ((b &&& 72#8) ||| ((b >>> 2) &&& 1#8)).toNat
        c / 16 = 4 ∧ (c / 8 % 2 = 1 ↔ b.toNat / 8 % 2 = 1) ∧ c % 2 * 8 = b.toNat / 4 % 2 * 8 := by decide +kernel
    have h := all b shape
    exact ⟨h.1, and_congr_right fun _ => h.2.1, h.2.2⟩
  · have all : ∀ b : BitVec 8, b.toNat < 128 → let c := ((b &&& 8#8) ||| ((b >>> 2) &&& 16#8) ||| ((b >>> 2) &&& 1#8)).toNat
        c < 128 ∧ (c / 8 % 2 = 1 ↔ b.toNat / 8 % 2 = 1) ∧
          c % 2 * 8 + c / 16 % 2 * 16 = b.toNat / 4 % 2 * 8 + b.toNat / 64 % 2 * 16 := by decide +kernel
    have h := all b shape
    exact ⟨h.1, and_congr_right fun _ => h.2.1, h.2.2⟩

/-- The new ModRM byte. -/
def modrm (group m : Std.U8) : Std.U8 := (192#u8 ||| ⟨group.bv <<< 3⟩) ||| (⟨m.bv >>> 3⟩ &&& 7#u8)

private theorem modes (group m : Std.U8) (small : group.val < 8) :
    (modrm group m).val / 64 = 3 ∧ (modrm group m).val / 8 % 8 = group.val ∧ (modrm group m).val % 8 = m.val / 8 % 8 := by
  obtain ⟨g⟩ := group
  obtain ⟨b⟩ := m
  have field : ∀ b : BitVec 8, ((b >>> 3) &&& 7#8).toNat = b.toNat / 8 % 8 ∧ ((b >>> 3) &&& 7#8) = ((b >>> 3).setWidth 3).setWidth 8 := by
    decide +kernel
  have all : ∀ (g r : BitVec 3), let c := ((192#8 ||| (g.setWidth 8 <<< 3)) ||| r.setWidth 8).toNat
      c / 64 = 3 ∧ c / 8 % 8 = g.toNat ∧ c % 8 = (r.setWidth 8).toNat := by decide +kernel
  have small : g.toNat < 8 := small
  have back : ∀ g : BitVec 8, g.toNat < 8 → g = (g.setWidth 3).setWidth 8 ∧ (g.setWidth 3).toNat = g.toNat := by
    decide +kernel
  have h := all (g.setWidth 3) ((b >>> 3).setWidth 3)
  rw [← (back g small).1, ← (field b).2, (field b).1, (back g small).2] at h
  exact h

private theorem kind_eq (k l : GotUse) : GotUse.Insts.CoreCmpPartialEqGotUse.eq k l = ok (decide (k = l)) := by
  cases k <;> cases l <;>
    simp [GotUse.Insts.CoreCmpPartialEqGotUse.eq, Discriminant.read_discriminant, GotUse.read_discriminant]

private theorem rex2_eq (q : Prefix) : Prefix.Insts.CoreCmpPartialEqPrefix.eq q Prefix.Rex2 = ok (decide (q = Prefix.Rex2)) := by
  cases q <;> simp [Prefix.Insts.CoreCmpPartialEqPrefix.eq, Discriminant.read_discriminant, Prefix.read_discriminant]

private theorem none_ne (q : Prefix) : core.cmp.PartialEq.ne.trait_default Prefix.Insts.CoreCmpPartialEqPrefix q Prefix.None =
    ok (decide (q ≠ Prefix.None)) := by
  cases q <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    Prefix.Insts.CoreCmpPartialEqPrefix.eq, Discriminant.read_discriminant, Prefix.read_discriminant]

private theorem shr3 (x : Std.U8) : x >>> 3#i32 = ok ⟨x.bv >>> 3⟩ := Straight.shr x 3#i32 (by decide)
private theorem shr2 (x : Std.U8) : x >>> 2#i32 = ok ⟨x.bv >>> 2⟩ := Straight.shr x 2#i32 (by decide)
private theorem shl3 (x : Std.U8) : x <<< 3#i32 = ok ⟨x.bv <<< 3⟩ := Straight.shl x 3#i32 (by decide)
private theorem wshr3 (x : Std.U8) : Std.U8.wrapping_shr x (IScalar.hcast .U32 3#i32) = ⟨x.bv >>> 3⟩ := rfl
private theorem wshr2 (x : Std.U8) : Std.U8.wrapping_shr x (IScalar.hcast .U32 2#i32) = ⟨x.bv >>> 2⟩ := rfl
private theorem wshl3 (x : Std.U8) : Std.U8.wrapping_shl x (IScalar.hcast .U32 3#i32) = ⟨x.bv <<< 3⟩ := rfl

private theorem rex2_exact (p : Std.U8) : rex2_reg_to_rm p = ok (swapped Prefix.Rex2 p) := by
  unfold rex2_reg_to_rm
  simp only [lift, shr2, wshr2, bind_ok, bind_tc_ok, swapped]

private theorem narrow (p : Std.U8) (rex : p.val / 16 = 4) (w : ¬ p.val / 8 % 2 = 1) :
    64#u8 ||| (⟨p.bv >>> 2⟩ &&& 1#u8) = swapped Prefix.Rex p := by
  obtain ⟨b⟩ := p
  have all : ∀ b : BitVec 8, b.toNat / 16 = 4 → ¬ b.toNat / 8 % 2 = 1 → 64#8 ||| ((b >>> 2) &&& 1#8) =
      (b &&& 72#8) ||| ((b >>> 2) &&& 1#8) := by decide +kernel
  exact (UScalar.eq_equiv_bv_eq _ _).mpr (all b rex w)

private theorem plain_modrm (m : Std.U8) : 192#u8 ||| (⟨m.bv >>> 3⟩ &&& 7#u8) = modrm 0#u8 m := by
  have zero : (192#u8 : Std.U8) ||| ⟨(0#u8 : Std.U8).bv <<< 3⟩ = 192#u8 := by decide +kernel
  rw [modrm, zero]

private theorem store (s : Slice Std.U8) (i : Std.Usize) (x : Std.U8) (room : i.val < s.val.length) :
    Slice.update s i x = ok (s.set i x) := by
  obtain ⟨v, run, rfl⟩ := Straight.result (Slice.update_spec s i x room)
  exact run

private theorem fetch (s : Slice Std.U8) (i : Std.Usize) (x : Std.U8) (is : s.val[i.val]? = some x) :
    Slice.index_usize s i = ok x := by
  simp [Slice.index_usize, is]

/-- The new opcode, and the operation's number in the ModRM byte. -/
def opcode (op : Std.U8) : Std.U8 := if op = 139#u8 then 199#u8 else if op = 133#u8 then 247#u8 else 129#u8
def number (op : Std.U8) : Std.U8 := if op = 139#u8 ∨ op = 133#u8 then 0#u8 else ⟨op.bv >>> 3⟩ &&& 7#u8

private theorem before (off c : Std.Usize) (k : Std.Usize) (room : k.val ≤ off.val) (is : c.val = off.val - k.val) :
    off - k = ok c ∧ Std.Usize.wrapping_sub off k = c := by
  obtain ⟨c', r, w, v⟩ := Straight.minusSize off k room
  have same : c' = c := UScalar.eq_of_val_eq (by rw [v, is])
  subst same
  exact ⟨r, w⟩

private theorem before_checked (off c : Std.Usize) (k : Std.Usize) (room : k.val ≤ off.val) (is : c.val = off.val - k.val) :
    Std.Usize.checked_sub off k = some c := by
  have h := Usize.checked_sub_bv_spec off k
  cases e : Std.Usize.checked_sub off k with
  | none => rw [e] at h; exact absurd room (by omega)
  | some z =>
    rw [e] at h
    exact congrArg some (UScalar.eq_of_val_eq (by rw [h.2.1, is]))

private theorem rex_range (p : Std.U8) (rex : p.val / 16 = 4) :
    core.ops.range.RangeInclusive.contains core.cmp.PartialOrdU8 core.cmp.PartialOrdU8 core.cmp.PartialOrdU8
      ⟨64#u8, 79#u8, false⟩ p = ok true := by
  have low : (64#u8 : Std.U8).val = 64 := rfl
  have high : (79#u8 : Std.U8).val = 79 := rfl
  simp [core.ops.range.RangeInclusive.contains, core.cmp.impls.PartialOrdU8.le]
  rw [ite_eq_right (by omega), decide_eq_true (show p.val ≤ 79 by omega)]

/-- What is written. The rewrite of a load doesn't read the opcode, so that can be another by then. -/
theorem edits (dst : Slice Std.U8) (off a b c : Std.Usize) (kind : GotUse) (q : Prefix) (p op m : Std.U8) (i : Insn)
    (room : off.val ≤ dst.val.length) (two : 2 ≤ off.val) (three : q ≠ .None → 3 ≤ off.val)
    (ia : q ≠ .None → a.val = off.val - 3) (ib : b.val = off.val - 2) (ic : c.val = off.val - 1)
    (rp : q ≠ .None → dst.val[a.val]? = some p) (ro : i.op ≠ .mov → dst.val[b.val]? = some op) (rm : dst.val[c.val]? = some m)
    (loaded : Loads q p.val op.val m.val i) (named : Named kind i) :
    rewrite_immediate dst off kind q =
      ok (((if q = Prefix.None then dst else dst.set a (swapped q p)).set b (opcode op)).set c (modrm (number op) m)) := by
  obtain ⟨rc, wc⟩ := before off c 1#usize (by change 1 ≤ _; omega) ic
  obtain ⟨rb, wb⟩ := before off b 2#usize two ib
  have fm := fetch dst _ m rm
  have fo := fun h => fetch dst _ op (ro h)
  obtain ⟨shape, does, -, -, wide, -⟩ := loaded
  have load : op = 139#u8 ↔ op.val = 0x8b := UScalar.eq_equiv _ _
  have test : op = 133#u8 ↔ op.val = 0x85 := UScalar.eq_equiv _ _
  have is_mov : i.op = .mov ↔ op = 139#u8 := by
    rw [load]
    simp only [loads] at does
    split at does
    · rename_i h; simp only [Option.some.injEq] at does; simp [h, ← does]
    · rename_i h
      split at does
      · simp only [Option.some.injEq] at does; simp [h, ← does]
      · split at does
        · simp only [Option.some.injEq] at does; simp [h, ← does]
        · cases does
  have w1 : ∀ (s : Slice Std.U8) x, s.val.length = dst.val.length → Slice.update s b x = ok (s.set b x) :=
    fun s x e => store s b x (by omega)
  have w2 : ∀ (s : Slice Std.U8) x, s.val.length = dst.val.length → Slice.update s c x = ok (s.set c x) :=
    fun s x e => store s c x (by omega)
  have size : ∀ (s : Slice Std.U8) (j : Std.Usize) x, (s.set j x).val.length = s.val.length := by
    intro s j x; simp
  unfold rewrite_immediate rewrite_mov_to_immediate
  simp only [kind_eq, rex2_eq, none_ne, rex2_exact, bind_ok, bind_tc_ok, lift, rc, wc, rb, wb, fm, shr3, shr2, shl3,
    wshr3, wshr2, wshl3]
  have mov : i.op = .mov → opcode op = 199#u8 ∧ number op = 0#u8 := by
    intro h; simp [opcode, number, is_mov.mp h]
  have alu : i.op ≠ .mov → (if op = 133#u8 then ok 247#u8 else ok 129#u8 : Result Std.U8) = ok (opcode op) ∧
      (if op = 133#u8 then ok 0#u8 else ok (⟨op.bv >>> 3⟩ &&& 7#u8) : Result Std.U8) = ok (number op) := by
    intro h
    have h := mt is_mov.mpr h
    have apart : ¬ (133#u8 : Std.U8) = 139#u8 := by decide
    by_cases t : op = 133#u8 <;> simp only [opcode, number, h, t, apart, ite_true, ite_false, or_true, or_false, or_self, and_self]
  cases q with
  | None =>
    have narrow_ : ¬ i.wide := by rw [wide]; simp [W]
    cases kind <;> simp only [Named] at named
    · exact absurd named.2 narrow_
    · simp only [reduceCtorEq, ne_eq, not_true_eq_false, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
        bind_ok, bind_tc_ok, w1 _ _ rfl, w2 _ _ (size _ _ _), mov named.1, plain_modrm]
    · exact absurd named.2 narrow_
    · simp only [reduceCtorEq, ne_eq, not_true_eq_false, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
        bind_ok, bind_tc_ok, w1 _ _ rfl, w2 _ _ (size _ _ _), alu named.1, fo named.1]
      rfl
  | Rex =>
    obtain ⟨ra, wa⟩ := before off a 3#usize (three (by simp)) (ia (by simp))
    have ca := before_checked off a 3#usize (three (by simp)) (ia (by simp))
    have fp := fetch dst _ p (rp (by simp))
    have w0 : ∀ x, Slice.update dst a x = ok (dst.set a x) := fun x => store dst a x (by have := three (by simp); have := ia (by simp); omega)
    have rex : p.val / 16 = 4 := shape
    have wide : i.wide ↔ p.val / 8 % 2 = 1 := by rw [wide]; simp [W]
    have low : (64#u8 : Std.U8).val = 64 := rfl
    have high : (71#u8 : Std.U8).val = 71 := rfl
    have keep : (p &&& 72#u8) ||| (⟨p.bv >>> 2⟩ &&& 1#u8) = swapped Prefix.Rex p := rfl
    have ranged := rex_range p rex
    cases kind <;> simp only [Named] at named
    · simp only [reduceCtorEq, ne_eq, not_false_eq_true, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
        bind_ok, bind_tc_ok, ra, wa, fp, w0, keep, w1 _ _ (size _ _ _), w2 _ _ ((size _ _ _).trans (size _ _ _)), mov named.1, plain_modrm]
    · have slim : ¬ p.val / 8 % 2 = 1 := mt wide.mpr named.2
      have l : 64 ≤ p.val := by omega
      have h : p.val ≤ 71 := by omega
      simp only [reduceCtorEq, ne_eq, not_false_eq_true, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
        bind_ok, bind_tc_ok, ca, core.option.Option.map, rewrite_immediate.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU8.call_once,
        UScalar.le_equiv, low, high, l, h, narrow p rex slim,
        ra, wa, fp, w0, keep, w1 _ _ (size _ _ _), w2 _ _ ((size _ _ _).trans (size _ _ _)), mov named.1, plain_modrm]
    all_goals
      simp only [reduceCtorEq, ne_eq, not_false_eq_true, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
        bind_ok, bind_tc_ok, ca, core.option.Option.map, rewrite_immediate.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeU8.call_once,
        core.ops.range.RangeInclusive.new, ranged, ra, wa, fp, w0, keep, w1 _ _ (size _ _ _), w2 _ _ ((size _ _ _).trans (size _ _ _)), alu named.1, fo named.1]
      rfl
  | Rex2 =>
    obtain ⟨ra, wa⟩ := before off a 3#usize (three (by simp)) (ia (by simp))
    have ca := before_checked off a 3#usize (three (by simp)) (ia (by simp))
    have fp := fetch dst _ p (rp (by simp))
    have w0 : ∀ x, Slice.update dst a x = ok (dst.set a x) := fun x => store dst a x (by have := three (by simp); have := ia (by simp); omega)
    cases kind <;> simp only [Named] at named
    · simp only [reduceCtorEq, ne_eq, not_false_eq_true, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
        bind_ok, bind_tc_ok, ra, wa, fp, w0, w1 _ _ (size _ _ _), w2 _ _ ((size _ _ _).trans (size _ _ _)), mov named.1, plain_modrm]
    · simp only [reduceCtorEq, ne_eq, not_false_eq_true, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
        bind_ok, bind_tc_ok, ra, wa, fp, w0, w1 _ _ (size _ _ _), w2 _ _ ((size _ _ _).trans (size _ _ _)), mov named.1, plain_modrm]
    all_goals
      simp only [reduceCtorEq, ne_eq, not_false_eq_true, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
        bind_ok, bind_tc_ok, ca, core.option.Option.map, rewrite_immediate.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeU8.call_once,
        ra, wa, fp, w0, w1 _ _ (size _ _ _), w2 _ _ ((size _ _ _).trans (size _ _ _)), alu named.1, fo named.1]
      rfl

private theorem coded (op : Std.U8) (o : Op) (is : loads op.val = some o) :
    immediate (opcode op).val (number op).val = some o ∧ (number op).val < 8 := by
  obtain ⟨b⟩ := op
  have all : ∀ b : BitVec 8, loads b.toNat ≠ none →
      let code := if b = 139#8 then 199#8 else if b = 133#8 then 247#8 else 129#8
      let group := if b = 139#8 ∨ b = 133#8 then 0#8 else (b >>> 3) &&& 7#8
      immediate code.toNat group.toNat = loads b.toNat ∧ group.toNat < 8 := by decide +kernel
  have h := all b (by change loads b.toNat = _ at is; rw [is]; simp)
  have load : ((⟨b⟩ : Std.U8) = 139#u8) ↔ b = 139#8 := UScalar.eq_equiv_bv_eq _ _
  have test : ((⟨b⟩ : Std.U8) = 133#u8) ↔ b = 133#8 := UScalar.eq_equiv_bv_eq _ _
  rw [← is]
  simp only [opcode, number, load, test]
  by_cases x : b = 139#8
  · simp only [x, ite_true, true_or] at h ⊢; exact h
  by_cases y : b = 133#8
  · simp only [y, ite_true, or_true] at h ⊢; exact h
  · simp only [x, y, ite_false, or_self] at h ⊢; exact h

private theorem at_back (l : List Std.U8) (off k : Nat) (x : Std.U8) (le : k ≤ off) (is : back l off k = some x.val) :
    l[off - k]? = some x := by
  rw [back, ite_eq_left le] at is
  cases e : l[off - k]? with
  | none => simp [e] at is
  | some y =>
    rw [e] at is
    exact congrArg some (UScalar.eq_of_val_eq (by simpa using is))

private theorem back_at (l : List Std.U8) (off k : Nat) (x : Std.U8) (le : k ≤ off) (is : l[off - k]? = some x) :
    back l off k = some x.val := by
  rw [back, ite_eq_left le, is]; rfl

/-- A load that the classifier accepts keeps its meaning when it takes the
    immediate, and nothing else in the section changes. -/
theorem rewrite_exact (dst : Slice Std.U8) (off : Std.Usize) (kind : GotUse) (q : Prefix) (p op m : Std.U8) (i : Insn)
    (room : off.val ≤ dst.val.length) (two : 2 ≤ off.val) (three : q ≠ .None → 3 ≤ off.val)
    (rp : q ≠ .None → back dst.val off.val 3 = some p.val) (ro : back dst.val off.val 2 = some op.val)
    (rm : back dst.val off.val 1 = some m.val)
    (loaded : Loads q p.val op.val m.val i) (named : Named kind i) :
    ∃ r p' op' m', rewrite_immediate dst off kind q = ok r ∧ r.val.length = dst.val.length ∧
      (q ≠ .None → back r.val off.val 3 = some p') ∧ back r.val off.val 2 = some op' ∧ back r.val off.val 1 = some m' ∧
      Immediate q p' op' m' i ∧
      ∀ k, k + 1 ≠ off.val → k + 2 ≠ off.val → (q ≠ .None → k + 3 ≠ off.val) → r.val[k]? = dst.val[k]? := by
  obtain ⟨b, -, -, ib⟩ := Straight.minusSize off 2#usize two
  obtain ⟨c, -, -, ic⟩ := Straight.minusSize off 1#usize (by change 1 ≤ _; omega)
  have ib : b.val = off.val - 2 := ib
  have ic : c.val = off.val - 1 := ic
  have there : ∃ a : Std.Usize, q ≠ .None → a.val = off.val - 3 := by
    by_cases h : q = .None
    · exact ⟨off, fun n => absurd h n⟩
    · obtain ⟨a, -, -, ia⟩ := Straight.minusSize off 3#usize (three h)
      exact ⟨a, fun _ => ia⟩
  obtain ⟨a, ia⟩ := there
  have run := edits dst off a b c kind q p op m i room two three ia ib ic
    (fun h => by rw [ia h]; exact at_back _ _ _ _ (three h) (rp h))
    (fun _ => by rw [ib]; exact at_back _ _ _ _ two ro) (by rw [ic]; exact at_back _ _ _ _ (by omega) rm) loaded named
  obtain ⟨shape, does, -, -, wide, register⟩ := loaded
  obtain ⟨code, small⟩ := coded op i.op does
  obtain ⟨mode, group, last⟩ := modes (number op) m small
  obtain ⟨shape', wide', register'⟩ := swaps q p shape
  have wide_len : (if q = Prefix.None then dst else dst.set a (swapped q p)).val.length = dst.val.length := by
    split
    · rfl
    · rw [Slice.set_val_eq, List.length_set]
  refine ⟨_, (swapped q p).val, (opcode op).val, (modrm (number op) m).val, run, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · split <;> simp
  · intro h
    have := ia h
    have := three h
    refine back_at _ _ _ _ (three h) ?_
    rw [ite_eq_right h]
    simp only [Slice.set_val_eq, ib, ic, ia h]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
  · refine back_at _ _ _ _ two ?_
    simp only [Slice.set_val_eq, ib, ic]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by rw [wide_len]; omega)]
  · refine back_at _ _ _ _ (by omega) ?_
    simp only [Slice.set_val_eq, ib, ic]
    rw [List.getElem?_set_self (by rw [List.length_set]; rw [wide_len]; omega)]
  · exact ⟨shape', by rw [group]; exact code, mode, wide.trans wide'.symm, by rw [last, register', register]⟩
  · intro k n1 n2 n3
    simp only [Slice.set_val_eq, ib, ic]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    split
    · rfl
    · rename_i h
      have := n3 h
      have := three h
      rw [Slice.set_val_eq, ia h, List.getElem?_set_ne (by omega)]

#print axioms classified
#print axioms rewrite_exact

end Got.Rewrite
