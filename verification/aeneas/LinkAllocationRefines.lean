import ElfReplaceSpans
import OverflowMode
import LinkAllocationMir
open Aeneas Aeneas.Std Result bald_elf_replace_spans

namespace LinkAllocation.Extracted

open OverflowMode

theorem returns {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

private theorem liftSub {x y z : Std.U64} (run : x - y = ok z) :
    x - y = ok z ∧ lift (Std.U64.wrapping_sub x y) = ok z :=
  ⟨run,congrArg ok (sub64 run).2⟩

abbrev Alignment := core.num.nonzero.NonZero Std.U64 core.num.niche_types.NonZeroU64Inner

def room (r : Room) : Mir.Room := ⟨r.size.val, r.start.val⟩
def cut (r : Room) (c : Std.U64 × Room) : Mir.Cut := ⟨room r, c.1.val, room c.2⟩

theorem create (start n : Std.U64) :
    Room.new start n ⦃ r => r.map room =
      if start.val + n.val < Mir.bound then some ⟨n.val, start.val⟩ else none ⦄ := by
  have sum := Std.U64.checked_add_bv_spec start n
  cases h : Std.U64.checked_add start n <;> rw [h] at sum <;> simp only at sum <;>
    simp [Room.new, h, room, lift]
  all_goals unfold Mir.bound; scalar_tac

theorem divide (r : Room) (n p : Std.U64) (ok : r.start.val + r.size.val < Mir.bound) :
    Room.split r n p ⦃ out => out.map (cut r) = Mir.split (room r) n.val p.val ⦄ := by
  unfold Mir.bound at ok
  have left := Std.U64.checked_sub_bv_spec r.size n
  unfold Room.split
  cases h : Std.U64.checked_sub r.size n with
  | none =>
    rw [h] at left
    simp [Mir.split, room, lift, left]
  | some spare =>
    rw [h] at left
    simp only at left
    have tail := Std.U64.checked_sub_bv_spec spare p
    simp only [lift, bind_ok, core.option.Try.branch]
    cases h2 : Std.U64.checked_sub spare p with
    | none =>
      rw [h2] at tail
      simp [Mir.split, room, Nat.not_lt.mpr left.1, left.2.1.symm, tail]
    | some rest =>
      rw [h2] at tail
      simp only at tail
      obtain ⟨base,addBase,at_post⟩ := returns
        (UScalar.add_spec (x := r.start) (y := p) (by scalar_tac))
      obtain ⟨stop,addEnd,i_post⟩ := returns
        (UScalar.add_spec (x := base) (y := n) (by scalar_tac))
      simp only [add64 addBase,add64 addEnd,bind_ok]
      simp [Mir.split, room, cut, Nat.not_lt.mpr left.1, left.2.1.symm,
        Nat.not_lt.mpr tail.1, tail.2.1, i_post, at_post]

theorem power (a : Std.U64) : (decide (Nat.isPowerOfTwo a.val)) = Mir.power a.val := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, Mir.power, decide_eq_true_eq]
  unfold Nat.isPowerOfTwo
  constructor
  · rintro ⟨k, hk⟩
    rw [hk, Nat.log2_two_pow]
    have h : a.val < 2^64 := by scalar_tac
    rw [hk] at h
    exact ⟨rfl, (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h⟩
  · exact fun h => ⟨_, h.1⟩

theorem place (r : Room) (n : Std.U64) (a : Alignment)
    (valid : r.start.val + r.size.val < Mir.bound) :
    Room.place r n a ⦃ out => out.map (cut r) =
      Mir.place ⟨n.val, a.inner.val.val⟩ (room r) ⦄ := by
  have nz := a.inner.property
  have pos : 1 ≤ a.inner.val.val := by omega
  simp only [Room.place, Mir.place, room, Mir.Request.a, max_eq_left pos]
  split
  · simp_all
  rename_i large
  have hn : ¬ r.size.val < n.val := large
  rw [ite_eq_right hn, Mir.padding]
  simp only [core.num.nonzero.NonZeroU64.is_power_of_two, UScalar.is_power_of_two, bind_ok,
    power, core.num.U64.wrapping_neg, core.num.nonzero.NonZero.get]
  split
  · obtain ⟨k,run,hk,_⟩ := returns
      (UScalar.sub_spec (x := a.inner.val) (y := 1#u64) (by scalar_tac))
    simp only [liftSub run,bind_ok]
    simpa [room, hk, show Std.U64.size = Mir.bound by simp [Std.U64.size, Std.U64.numBits, Mir.bound]] using
      divide r n (UScalar.wrapping_sub 0#u64 r.start &&& k) valid
  · unfold padding_needed block_offset core.num.nonzero.RemU64NonZeroU64.rem
    step as ⟨x, hx⟩
    split
    · rename_i he
      rw [ite_eq_left (show r.start.val % a.inner.val.val = 0 from by rw [←hx, he]; rfl)]
      simpa [room] using divide r n 0#u64 valid
    · rename_i he
      have ne : x.val ≠ 0 := by scalar_tac
      have small := Nat.mod_lt r.start.val pos
      rw [ite_eq_right (hx ▸ ne)]
      simp only [core.num.nonzero.NonZero.get, bind_ok]
      obtain ⟨p,run,hp,_⟩ := returns
        (UScalar.sub_spec (x := a.inner.val) (y := x) (by omega))
      simp only [sub64 run]
      simpa [room, hp, hx] using divide r n p valid

open cursor

def project (c : Cursor) : Mir.Cursor := ⟨c.next.val, c.end.val⟩

def result (r : core.result.Result Std.U64 String × Cursor) : Option Nat × Mir.Cursor :=
  (match r.1 with | .Ok p => some p.val | .Err _ => none, project r.2)

@[step] theorem full (c : Cursor) (size p : Std.U64) (h : c.next ≤ c.end) :
    c.full size p ⦃ _ => True ⦄ := by
  obtain ⟨left,run,_⟩ := returns
    (UScalar.sub_spec (x := c.end) (y := c.next) h)
  simp only [Cursor.full,liftSub run,bind_ok]
  simp [core.fmt.rt.Argument.new_display, core.fmt.rt.Argument.new_lower_hex,
    core.fmt.Arguments.new, alloc.fmt.format, core.hint.must_use]
  erw [bind_ok, bind_ok, bind_ok, bind_ok]
  simp

set_option maxRecDepth 4096 in
theorem advance (c : Cursor) (size : Std.U64) (p : Option Std.U64)
    (ok : c.next ≤ c.end) :
    c.take_aligned p size ⦃ r =>
      result r = Mir.advance (p.map UScalar.val) size.val (project c) ⦄ := by
  cases p with
  | none =>
    have text : alloc.string.String.Insts.CoreConvertFromShared0Str.from
        (toStr "aligning the next patch address exceeds the address space") =
        .ok "aligning the next patch address exceeds the address space" := by
      unfold alloc.string.String.Insts.CoreConvertFromShared0Str.from
      generalize he : String.fromUTF8? _ = out
      have h : out = some "aligning the next patch address exceeds the address space" := by
        rw [← he]; decide +kernel
      rw [h]
    simp [Cursor.take_aligned, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, text, result, Mir.advance]
  | some p =>
    have sum := Std.U64.checked_add_bv_spec p size
    simp only [Cursor.take_aligned, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, Option.map_some, Mir.advance]
    cases h : Std.U64.checked_add p size <;> rw [h] at sum <;> simp only at sum <;> step*
    all_goals
      split <;> simp [result, project] <;> unfold Mir.bound project at * <;> scalar_tac

theorem invert (x : Std.U64) :
    (~~~ x).val = (Mir.bound - 1) ^^^ x.val := by
  change (~~~ x.bv).toNat = _
  rw [← BitVec.allOnes_xor, BitVec.toNat_xor, BitVec.toNat_allOnes]
  rfl

private theorem alignedPower (x a : Std.U64) (ha : Mir.power a.val = true) :
    bald_arithmetic.checked_align_up_pow2 x a ⦃ r =>
      r.map UScalar.val = Mir.aligned x.val a.val ⦄ := by
  have pos : 0 < a.val := Nat.pos_of_isPowerOfTwo (by rw [← power, decide_eq_true_eq] at ha; exact ha)
  simp only [bald_arithmetic.checked_align_up_pow2, bald_arithmetic.Pow2Alignment.new,
    core.num.U64.is_power_of_two, UScalar.is_power_of_two, power, ha, ↓reduceIte,
    bind_ok, bald_arithmetic.Pow2Alignment.checked_align_up, Mir.aligned]
  obtain ⟨k,run,hk,_⟩ := returns (UScalar.sub_spec (x := a) (y := 1#u64) (by scalar_tac))
  simp only [sub64 run,lift,bind_ok]
  have sum := Std.U64.checked_add_bv_spec x k
  cases h : Std.U64.checked_add x k <;> rw [h] at sum <;> simp only at sum
  · rw [ite_eq_right (show ¬ x.val + (a.val - 1) < Mir.bound by unfold Mir.bound; scalar_tac)]
    simp
  · unfold bald_arithmetic.Pow2Alignment.align_down
    rw [ite_eq_left (show x.val + (a.val - 1) < Mir.bound by unfold Mir.bound; scalar_tac)]
    simp [sub64 run,lift,sum.2.1,hk,invert]

theorem alignedOther (x : Std.U64) (a : Alignment) :
    next_block x a ⦃ r => r.map UScalar.val =
      let y := x.val - x.val % a.inner.val.val + a.inner.val.val
      if y < Mir.bound then some y else none ⦄ := by
  have nz := a.inner.property
  unfold next_block block_offset core.num.nonzero.RemU64NonZeroU64.rem
  step as ⟨r,hr⟩
  have small := Nat.mod_le x.val a.inner.val.val
  obtain ⟨k,run,hk,_⟩ := returns
    (UScalar.sub_spec (x := x) (y := r) (by omega))
  simp only [liftSub run,bind_ok]
  have sum := Std.U64.checked_add_bv_spec k a.inner.val
  simp only [core.num.nonzero.NonZero.get, bind_ok, WP.spec_ok]
  cases h : Std.U64.checked_add k a.inner.val <;> rw [h] at sum <;> simp only at sum

  all_goals split <;> simp <;> unfold Mir.bound at * <;> scalar_tac

private def normalized (a : Std.U64) : Alignment :=
  if h : a.val = 0 then core.num.nonzero.NonZeroU64.MIN else ⟨⟨a,h⟩⟩

private theorem norm (a : Std.U64) :
    (normalized a).inner.val.val = max a.val 1 := by
  unfold normalized
  split
  · rename_i h
    simp [core.num.nonzero.NonZeroU64.MIN, h]
  · simp only; omega

theorem append (c : Cursor) (n a : Std.U64) (valid : c.next ≤ c.end) :
    c.take n a ⦃ r => result r = Mir.append (project c) ⟨n.val, a.val⟩ ⦄ := by
  have ha : (do
      let o ← core.num.nonzero.NonZero.new core.num.nonzero.ZeroablePrimitiveU64 a
      lift (core.option.Option.unwrap_or o core.num.nonzero.NonZeroU64.MIN)) =
        ok (normalized a) := by
    by_cases h : a.val = 0 <;>
      simp [normalized, h, core.option.Option.unwrap_or, lift]
  simp only [core.num.nonzero.NonZero.new, lift, bind_ok, Result.ok.injEq] at ha
  simp only [Cursor.take, core.num.nonzero.NonZero.new, lift, ha, bind_ok,
    core.num.nonzero.NonZeroU64.is_power_of_two, UScalar.is_power_of_two, power,
    Mir.append, Mir.Request.a, ← norm, show (project c).next = c.next.val by rfl]
  generalize normalized a = z
  split
  · rename_i hp
    obtain ⟨p, run, eq⟩ := returns (alignedPower c.next z.inner.val hp)
    simp only [core.num.nonzero.NonZero.get, bind_ok, run]
    rw [← eq]
    exact advance c n p valid
  · rename_i hp
    rw [Mir.aligned, ite_eq_right hp]
    split
    · rename_i hz
      simp only [bind_ok]
      have h : c.next.val = 0 := by simp [hz]
      rw [ite_eq_left h]
      simpa using advance c n (some 0#u64) valid
    · rename_i hz
      have h : c.next.val ≠ 0 := by scalar_tac
      rw [ite_eq_right h]
      obtain ⟨prev,sub,hprev,_⟩ := returns
        (UScalar.sub_spec (x := c.next) (y := 1#u64) (by scalar_tac))
      have value : prev.val = c.next.val - 1 := hprev
      obtain ⟨p, run, eq⟩ := returns (alignedOther prev z)
      rw [value] at eq
      simp only [sub64 sub,run,bind_ok]
      simpa [eq,project] using advance c n p valid

#print axioms create
#print axioms place
#print axioms append

end LinkAllocation.Extracted
