import LoaderEncode

/-! The repair of one loader row, and the rows an input reserves in the output. -/
open Aeneas Aeneas.Std Result bald_elf_incr_loader
set_option linter.unusedSimpArgs false

namespace Loader

/-- An x86-64 `Elf64_Rela` with type R_X86_64_RELATIVE and no symbol. -/
def relative (address addend : Std.U64) : Bytes := b64 address ++ (b64 8#u64 ++ b64 addend)

/-- What a repair does to a site, for an image and an address. -/
def fixed (s : Site) (image : Bytes) (address old new : Std.U64) (r : Option Repair) : Prop :=
  match s.row with
  | none => r = if Sound s ∧ s.address = address then some .Unchanged else none
  | some o => if Sound s ∧ s.address = address ∧ o.val + 24 ≤ image.length ∧ (image.drop o.val).take 24 = relative address old then
      if old = new then r = some .Unchanged else ∃ k, k.val = o.val + 16 ∧ r = some (.Write k new)
    else r = none

theorem repair_exact (s : Site) (image : Slice Std.U8) (address old new : Std.U64) :
    ∃ r, repair s image address old new = ok r ∧ fixed s image.val address old new r := by
  unfold repair
  simp only [checked_exact, bind_ok, bind_tc_ok]
  by_cases sound : Sound s
  case neg =>
    refine ⟨none, by simp [sound, core.option.Try.branch, core.option.FromResidual.from_residual], ?_⟩
    unfold fixed
    split <;> simp [sound]
  rw [ite_eq_left sound]
  simp only [core.option.Try.branch, bind_ok, bind_tc_ok]
  unfold repair_checked
  have differ : core.cmp.PartialEq.ne.trait_default RuntimeAddress.Insts.CoreCmpPartialEqRuntimeAddress s.address address =
      ok (decide (s.address ≠ address)) := by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, RuntimeAddress.Insts.CoreCmpPartialEqRuntimeAddress.eq]
    exact UScalar.eq_equiv _ _
  simp only [differ, bind_ok, bind_tc_ok]
  by_cases same : s.address = address
  case neg =>
    refine ⟨none, by simp [same], ?_⟩
    unfold fixed
    split <;> simp [same]
  simp only [same, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
  have plain : ∀ o ∈ s.row, o.val + 24 < 2 ^ 64 := sound.2
  cases row : s.row with
  | none => exact ⟨_, rfl, by simp [fixed, row, sound, same]⟩
  | some o =>
  have small : o.val + 24 < 2 ^ 64 := plain o row
  simp only [fixed, row, sound, same, true_and]
  obtain ⟨q, rq, fits, big⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec o)
  have cap := image.property
  simp only [rq, bind_ok, bind_tc_ok]
  by_cases low : o.val ≤ Std.Usize.max
  case neg =>
    rw [big (by omega)]
    refine ⟨none, by simp only [core.result.Result.ok, bind_ok, bind_tc_ok, core.option.Try.branch, core.option.FromResidual.from_residual], ?_⟩
    rw [ite_eq_right (fun h => by omega)]
  obtain ⟨c, rfl, isc⟩ := fits low
  simp only [core.result.Result.ok, bind_ok, bind_tc_ok, lift]
  have add := Std.Usize.checked_add_bv_spec c 24#usize
  cases ra : Std.Usize.checked_add c 24#usize with
  | none =>
    rw [ra] at add
    have add : Std.Usize.max < c.val + 24 := add
    refine ⟨none, by simp only [bind_ok, bind_tc_ok, core.option.Try.branch, ra, core.option.FromResidual.from_residual], ?_⟩
    rw [ite_eq_right (fun h => by omega)]
  | some e =>
  rw [ra] at add
  have ise : e.val = c.val + 24 := add.2.1
  obtain ⟨t, run, none_, some_⟩ := middle image c e (by omega)
  simp only [bind_ok, bind_tc_ok, core.slice.Slice.get, run]
  cases t with
  | none =>
    have := none_ rfl
    refine ⟨none, by simp only [bind_ok, bind_tc_ok, core.option.Try.branch, ra, run, core.option.FromResidual.from_residual], ?_⟩
    rw [ite_eq_right (fun h => by omega)]
  | some t =>
  obtain ⟨room, ist⟩ := some_ t rfl
  rw [ise, isc, Nat.add_sub_cancel_left] at ist
  have len : t.val.length = 24 := by rw [ist, List.length_take, List.length_drop]; omega
  rw [← ist]
  obtain ⟨t1, r1, i1⟩ : ∃ u : Slice Std.U8, core.slice.index.SliceIndexRangeToUsizeSlice.index {«end» := 8#usize} t = ok u ∧
      u.val = t.val.take 8 := by
    have room : (8#usize : Std.Usize).val ≤ t.length := by change 8 ≤ t.val.length; omega
    refine ⟨_, by simp only [core.slice.index.SliceIndexRangeToUsizeSlice.index, room, ite_true]; rfl, by simp [List.slice]⟩
  obtain ⟨t2, r2, -, i2⟩ := cut t 8#usize 16#usize (by decide) (by rw [len]; decide)
  change t2.val = (t.val.drop 8).take 8 at i2
  obtain ⟨t3, r3, i3⟩ : ∃ u : Slice Std.U8, core.slice.index.SliceIndexRangeFromUsizeSlice.index {start := 16#usize} t = ok u ∧
      u.val = t.val.drop 16 := by
    have room : (16#usize : Std.Usize).val ≤ t.length := by change 16 ≤ t.val.length; omega
    refine ⟨t.drop 16#usize, ?_, by simp [Slice.drop]⟩
    simp only [core.slice.index.SliceIndexRangeFromUsizeSlice.index, room, ite_true]
  obtain ⟨x, ix⟩ := back64 t1.val (by rw [i1, List.length_take]; omega)
  obtain ⟨y, iy⟩ := back64 t2.val (by rw [i2, List.length_take, List.length_drop]; omega)
  obtain ⟨z, iz⟩ := back64 t3.val (by rw [i3, List.length_drop]; omega)
  have inj : ∀ a b : Std.U64, b64 a = b64 b → a = b := fun a b h => by
    apply UScalar.eq_of_val_eq
    have := congrArg Stub.unsigned h
    rwa [b64, b64, LeFields.value64, LeFields.value64] at this
  have whole : t.val = b64 x ++ (b64 y ++ b64 z) := by
    have e := List.take_append_drop 8 (t.val.drop 8)
    rw [List.drop_drop] at e
    rw [ix, iy, iz, i1, i2, i3, e, List.take_append_drop]
  have meaning : t.val = relative address old ↔ x = address ∧ y = 8#u64 ∧ z = old := by
    rw [whole, relative]
    constructor
    · intro h
      obtain ⟨a, h⟩ := List.append_inj h (by rw [l64, l64])
      obtain ⟨b, h⟩ := List.append_inj h (by rw [l64, l64])
      exact ⟨inj _ _ a, inj _ _ b, inj _ _ h⟩
    · rintro ⟨rfl, rfl, rfl⟩; rfl
  have kind : core.convert.num.FromU64U32.from bald_elf_types.R_X86_64_RELATIVE = 8#u64 := by
    simp [bald_elf_types.R_X86_64_RELATIVE]; rfl
  simp only [core.option.Try.branch, ra, run, core.slice.index.Slice.index, r1, r2, r3, number_exact t1 x ix.symm, number_exact t2 y iy.symm,
    number_exact t3 z iz.symm, bind_ok, bind_tc_ok, kind, meaning]
  by_cases hx : x = address
  case neg => exact ⟨none, by simp [hx], by simp [hx]⟩
  by_cases hy : y = 8#u64
  case neg => exact ⟨none, by simp [hx, hy], by simp [hx, hy]⟩
  by_cases hz : z = old
  case neg => exact ⟨none, by simp [hx, hy, hz], by simp [hx, hy, hz]⟩
  have fits : o.val + 24 ≤ image.val.length := by omega
  subst hx hy hz
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, and_self, and_true, fits, ite_true]
  by_cases hn : z = new
  · subst hn
    refine ⟨some .Unchanged, ?_, by simp⟩
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
  · obtain ⟨k, plus, wplus, isk⟩ := Straight.plus64 o 16#u64 (by
      have cap : Std.U64.max = 2 ^ 64 - 1 := by scalar_tac
      rw [cap]; change o.val + 16 ≤ _; omega)
    have : (z != new) = true := bne_iff_ne.mpr hn
    refine ⟨some (.Write k new), ?_, by rw [ite_eq_right hn]; exact ⟨k, isk, rfl⟩⟩
    simp only [this, ite_true, plus, wplus, lift, bind_ok, bind_tc_ok]

theorem take_exact (cursor : Std.U64) (count : Std.Usize) : ∃ o c, capture.RelaRun.take cursor count = ok (o, c) ∧
    if cursor.val + 24 * count.val < 2 ^ 64 then o = some ⟨cursor, count⟩ ∧ c.val = cursor.val + 24 * count.val
    else o = none ∧ c = cursor := by
  have stride : capture.RelaRun.STRIDE = 24#usize := by simp [capture.RelaRun.STRIDE]
  have w1 := wide count
  have w2 : (UScalar.cast .U64 (24#usize : Std.Usize)).val = 24 := wide 24#usize
  have cap : Std.U64.max = 2 ^ 64 - 1 := by scalar_tac
  unfold capture.RelaRun.take
  simp only [lift, bind_ok, bind_tc_ok, stride]
  have mul := U64.checked_mul_bv_spec (UScalar.cast .U64 count) (UScalar.cast .U64 24#usize)
  rw [w1, w2, cap] at mul
  cases rm : U64.checked_mul (UScalar.cast .U64 count) (UScalar.cast .U64 24#usize) with
  | none =>
    rw [rm] at mul
    have mul : 2 ^ 64 - 1 < count.val * 24 := mul
    refine ⟨none, cursor, by simp only [bind_ok, bind_tc_ok, core.option.Try.branch, core.option.FromResidual.from_residual], ?_⟩
    rw [ite_eq_right (by omega)]; exact ⟨rfl, rfl⟩
  | some z =>
  rw [rm] at mul
  have isz : z.val = count.val * 24 := mul.2.1
  have add := U64.checked_add_bv_spec cursor z
  rw [cap] at add
  cases ra : U64.checked_add cursor z with
  | none =>
    rw [ra] at add
    have add : 2 ^ 64 - 1 < cursor.val + z.val := add
    refine ⟨none, cursor, by simp only [bind_ok, bind_tc_ok, core.option.Try.branch, ra, core.option.FromResidual.from_residual], ?_⟩
    rw [ite_eq_right (by omega)]; exact ⟨rfl, rfl⟩
  | some e =>
  rw [ra] at add
  have low : cursor.val + z.val ≤ 2 ^ 64 - 1 := add.1
  have ise : e.val = cursor.val + z.val := add.2.1
  refine ⟨some ⟨cursor, count⟩, e, by simp only [bind_ok, bind_tc_ok, core.option.Try.branch, ra], ?_⟩
  rw [ite_eq_left (by omega)]; exact ⟨rfl, by omega⟩

/-- The offset of a row of a run, as a number. -/
theorem offset_exact (r : capture.RelaRun) (fits : r.start.val + 24 * r.count.val < 2 ^ 64) (i : Std.Usize) :
    ∃ o, capture.RelaRun.offset r i = ok o ∧
      if i.val < r.count.val then ∃ k, o = some k ∧ k.val = r.start.val + 24 * i.val else o = none := by
  have stride : capture.RelaRun.STRIDE = 24#usize := by simp [capture.RelaRun.STRIDE]
  have w1 := wide i
  have w2 : (UScalar.cast .U64 (24#usize : Std.Usize)).val = 24 := wide 24#usize
  have cap : Std.U64.max = 2 ^ 64 - 1 := by scalar_tac
  unfold capture.RelaRun.offset
  by_cases c : i.val < r.count.val
  · have test : ¬ (i ≥ r.count) := fun h => by have : r.count.val ≤ i.val := h; omega
    obtain ⟨z, mul, wmul, isz⟩ := Straight.times64 (UScalar.cast .U64 i) (UScalar.cast .U64 24#usize) (by rw [w1, w2, cap]; omega)
    rw [w1, w2] at isz
    obtain ⟨e, add, wadd, ise⟩ := Straight.plus64 r.start z (by rw [cap]; omega)
    refine ⟨some e, ?_, by rw [ite_eq_left c]; exact ⟨e, rfl, by omega⟩⟩
    rw [ite_eq_right test]
    simp only [lift, bind_ok, bind_tc_ok, stride, mul, wmul, add, wadd]
  · refine ⟨none, ?_, by rw [ite_eq_right c]⟩
    rw [ite_eq_left (show i ≥ r.count from Nat.le_of_not_lt c)]

#print axioms repair_exact
#print axioms take_exact
#print axioms offset_exact
end Loader
