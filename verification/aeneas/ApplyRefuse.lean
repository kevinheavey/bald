import ApplyAbsent

/-! A value that does not fit stops the link. This covers the relocations of a
static executable. GNU ld's mode takes more values than the reference in a field of 8 or 16 bits, and LLD's
mode takes a negative size in 32 bits (`Strict`). -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false

namespace Apply
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}

/-- The functions that write the text of an error return. -/
structure Speaks (σ : Type) [Foreign σ] [ForeignCalls σ] : Prop where
  located : ∀ o t n s k what, ∃ e, bald_output_apply_x86_64_errors.located_reloc_err (σ := σ) o t n s k what = ok e
  short : ∀ o t n what, ∃ e, bald_output_apply_errors.reloc_err (σ := σ) o t n what = ok e

/-- The function returned an error. -/
def Refused (r : Result (core.result.Result Bool anyhow.Error × Slice Std.U8)) : Prop := ∃ e u, r = ok (.Err e, u)

/-- The codes that a static executable can hold, without those that change code. -/
def staticCodes : List Nat := [1, 2, 4, 10, 11, 12, 13, 14, 15, 18, 23, 24, 32, 33]

/-- Bald and the reference agree on the values that this field can hold. -/
structure Strict (lld : Bool) (n : Nat) (m : SystemLink.Meaning) (a : Int) : Prop where
  narrow : n = 12 ∨ n = 13 ∨ n = 14 → lld = true
  size : n = 32 → lld = true → 0 ≤ SystemLink.reduce .signed (m.size + a)

theorem reported (h : Speaks σ) (i : ApplyInput (σ := σ)) (what : Str) : ∃ e, i.range_error false what = ok (.Err e) := by
  obtain ⟨e, run⟩ := h.located i.obj i.rtype i.sym_idx (UScalar.cast .Usize i.job.section.section) i.rela.r_offset what
  exact ⟨e, by simp only [ApplyInput.range_error, bald_input_types.InputSectionId.impl.section, bald_input_types.SectionId.index,
    bald_output_apply_x86_64_errors.range_error, uncurry, run, bind_ok, bind_tc_ok, ite_false, Bool.false_eq_true]⟩

theorem outside (low high v : Std.I64) (h : ¬ (low.val ≤ v.val ∧ v.val < high.val)) : core.ops.range.Range.contains
    core.cmp.PartialOrdI64 core.cmp.PartialOrdI64 core.cmp.PartialOrdI64 { start := low, «end» := high } v = ok false := by
  by_cases a : low.val ≤ v.val
  · have b : ¬ v.val < high.val := fun b => h ⟨a, b⟩
    simp [core.ops.range.Range.contains, core.cmp.impls.PartialOrdI64.le, core.cmp.impls.PartialOrdI64.lt, b]
  · simp [core.ops.range.Range.contains, core.cmp.impls.PartialOrdI64.le, core.cmp.impls.PartialOrdI64.lt, Int.not_le.mp a]

theorem pc32_none (s a p : Std.I64) (h : ¬ Small 32 (core.num.I64.wrapping_sub (core.num.I64.wrapping_add s a) p).val) :
    bald_output_apply_util.pc32_value s a p = ok (.Err ()) := by
  obtain ⟨o, run, _, no⟩ := signed_word (core.num.I64.wrapping_sub (core.num.I64.wrapping_add s a) p)
  simp only [bald_output_apply_util.pc32_value, lift, bind_ok, bind_tc_ok, run, no h, core.option.Option.ok_or]

theorem small_not {n : Nat} {x : Int} (pos : n = 8 ∨ n = 16 ∨ n = 32) (h : CoreLink.Patch.Fit.signed.within n (x + ((0 : Nat) : Int)) = false) : ¬ Small n x := by
  simp only [CoreLink.Patch.Fit.within, decide_eq_false_iff_not] at h
  unfold Small
  rcases pos with rfl | rfl | rfl <;> norm_num at * <;> omega

macro "stops" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [$ls,*, core.result.Result.is_err, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, core.convert.FromSame.from, lift, bind_ok, bind_tc_ok, Bool.false_eq_true, ite_true, ite_false])

/-- The dispatcher refuses a value that does not fit. -/
theorem refused (speaks : Speaks σ) (s : Slice Std.U8) (i : ApplyInput (σ := σ)) (m : SystemLink.Meaning) (field : Nat) {r : SystemLink.Rule}
    (code_ : i.rtype.val ∈ staticCodes)
    (known : SystemLink.X86.rule i.rtype.val = some r) (finds : Finds s i m i.rtype.val) (place : At i.place field)
    (strict : Strict i.layout.lld i.rtype.val m i.addend.val)
    (over : r.holds (SystemLink.reduce r.fit (r.value.compute m i.addend.val field)) = false)
    (big : Roomy s) (room : i.off.val + r.width ≤ s.val.length) : Refused (apply false s i) := by
  have a := Is.self i.addend
  obtain ⟨n, is⟩ : ∃ n, i.rtype.val = n := ⟨_, rfl⟩
  have lt : n < 52 := by rw [is] at code_; simp [staticCodes] at code_; omega
  rw [is] at known finds code_ strict
  have word := code is (by omega)
  interval_cases n <;> first
    | exact absurd code_ (by decide)
    | (obtain rfl := Option.some.inj known
       simp only [SystemLink.Rule.holds, SystemLink.Rule.whole, SystemLink.Value.compute, Nat.cast_one, Int.emod_one, beq_self_eq_true,
         Bool.and_true] at over room)
  case «2» =>
    have e : apply false s i = basic.apply false s i .PcRelative32 := by enter word big room
    obtain ⟨t, here, found, straight, at_⟩ := finds
    have far := small_not (by decide) over
    rw [← ((at_.add a).sub place).val] at far
    obtain ⟨x, tells⟩ := reported speaks i (toStr "out of range (target too far)")
    exact ⟨x, s, by rw [e]; stops [basic.apply, here, found, straight, pc32_none _ _ _ far, tells]⟩
  case «4» =>
    have e : apply false s i = basic.apply false s i .PcRelative32 := by enter word big room
    obtain ⟨t, here, found, straight, at_⟩ := finds
    have far := small_not (by decide) over
    rw [← ((at_.add a).sub place).val] at far
    obtain ⟨x, tells⟩ := reported speaks i (toStr "out of range (target too far)")
    exact ⟨x, s, by rw [e]; stops [basic.apply, here, found, straight, pc32_none _ _ _ far, tells]⟩
  case «10» =>
    have e : apply false s i = basic.apply false s i .Absolute32 := by enter word big room
    have v := finds.2.add a
    have high : IScalar.hcast .U64 (core.num.I64.wrapping_add i.symbol i.addend) > UScalar.cast .U64 core.num.U32.MAX := by
      rw [gt_iff_lt, UScalar.lt_equiv, v.word64]
      have top : (UScalar.cast .U64 core.num.U32.MAX : Std.U64).val = 2 ^ 32 - 1 := by decide +kernel
      simp only [CoreLink.Patch.Fit.within, SystemLink.reduce, decide_eq_false_iff_not] at over
      rw [top]; simp only [CoreLink.Patch.word]; norm_num at over ⊢; omega
    obtain ⟨x, tells⟩ := reported speaks i (toStr "out of range for R_X86_64_32")
    exact ⟨x, s, by rw [e]; stops [basic.apply, narrow i finds.1, high, tells]⟩
  case «11» =>
    have e : apply false s i = basic.apply false s i .Signed32 := by enter word big room
    have far := small_not (by decide) over
    rw [← (Is.add finds a).val] at far
    obtain ⟨x, tells⟩ := reported speaks i (toStr "out of range for R_X86_64_32S")
    exact ⟨x, s, by rw [e]; stops [basic.apply, check_i32, far, tells]⟩
  case «12» =>
    have lld := strict.narrow (by decide)
    have e : apply false s i = basic.apply false s i .Absolute16 := by enter word big room
    have far : ¬ (-2 ^ 15 ≤ SystemLink.reduce .signed ((m.symbol : Int) + i.addend.val) ∧ SystemLink.reduce .signed ((m.symbol : Int) + i.addend.val) < 2 ^ 16) := by
      simp only [CoreLink.Patch.Fit.within, SystemLink.reduce, decide_eq_false_iff_not] at over ⊢; norm_num at over ⊢; omega
    rw [← (Is.add finds a).val] at far
    generalize eq : core.num.I64.wrapping_add i.symbol i.addend = w at *
    obtain ⟨x, tells⟩ := reported speaks i (toStr "out of range for R_X86_64_16")
    exact ⟨x, s, by rw [e]; stops [basic.apply, eq, lld, outside (-32768)#i64 65536#i64 w (by simp; omega), tells]⟩
  case «13» =>
    have lld := strict.narrow (by decide)
    have e : apply false s i = basic.apply false s i .PcRelative16 := by enter word big room
    have far := small_not (by decide) over
    rw [← ((Is.add finds a).sub place).val] at far
    simp only [Small] at far
    generalize eq : core.num.I64.wrapping_sub (core.num.I64.wrapping_add i.symbol i.addend) i.place = w at *
    obtain ⟨x, tells⟩ := reported speaks i (toStr "out of range for R_X86_64_PC16")
    exact ⟨x, s, by rw [e]; stops [basic.apply, eq, lld, outside (-32768)#i64 32768#i64 w (by simp; omega), tells, uncurry]⟩
  case «14» =>
    have lld := strict.narrow (by decide)
    have e : apply false s i = basic.apply false s i .Absolute8 := by enter word big room
    have far : ¬ (-2 ^ 7 ≤ SystemLink.reduce .signed ((m.symbol : Int) + i.addend.val) ∧ SystemLink.reduce .signed ((m.symbol : Int) + i.addend.val) < 2 ^ 8) := by
      simp only [CoreLink.Patch.Fit.within, SystemLink.reduce, decide_eq_false_iff_not] at over ⊢; norm_num at over ⊢; omega
    rw [← (Is.add finds a).val] at far
    generalize eq : core.num.I64.wrapping_add i.symbol i.addend = w at *
    obtain ⟨x, tells⟩ := reported speaks i (toStr "out of range for R_X86_64_8")
    exact ⟨x, s, by rw [e]; stops [basic.apply, eq, lld, outside (-128)#i64 256#i64 w (by simp; omega), tells]⟩
  case «15» =>
    have e : apply false s i = basic.apply false s i .PcRelative8 := by enter word big room
    have far := small_not (by decide) over
    rw [← ((Is.add finds a).sub place).val] at far
    simp only [Small] at far
    generalize eq : core.num.I64.wrapping_sub (core.num.I64.wrapping_add i.symbol i.addend) i.place = w at *
    obtain ⟨x, tells⟩ := reported speaks i (toStr "out of range for R_X86_64_PC8")
    have low : (w < IScalar.cast .I64 core.num.I8.MIN) ↔ w.val < -2 ^ 7 := by
      rw [IScalar.lt_equiv, show (IScalar.cast .I64 core.num.I8.MIN : Std.I64).val = -2 ^ 7 by decide +kernel]
    have high : (w > IScalar.cast .I64 core.num.I8.MAX) ↔ 2 ^ 7 - 1 < w.val := by
      rw [gt_iff_lt, IScalar.lt_equiv, show (IScalar.cast .I64 core.num.I8.MAX : Std.I64).val = 2 ^ 7 - 1 by decide +kernel]
    by_cases b : w.val < -2 ^ 7
    · exact ⟨x, s, by rw [e]; stops [basic.apply, eq, low.mpr b, tells]⟩
    · exact ⟨x, s, by rw [e]; stops [basic.apply, eq, mt low.mp b, high.mpr (by omega), tells]⟩
  case «23» =>
    have e : apply false s i = tls.apply false s i (.Offset .Tp32) := by enter word big room
    obtain ⟨t, run, at_, thread⟩ := finds
    have far := small_not (by decide) over
    rw [← ((at_.add a).sub thread).val] at far
    have tells (what : Str) := reported speaks i what
    have put (what : Str) : ∃ x, tls.put_i32 false s i (core.num.I64.wrapping_sub (core.num.I64.wrapping_add t i.addend) i.thread_pointer) what = ok (.Err x, s) := by
      obtain ⟨x, h⟩ := tells what
      exact ⟨x, by stops [tls.put_i32, check_i32, far, h]⟩
    choose x put using put
    exact ⟨x (toStr "TP offset out of range"), s, by rw [e]; stops [tls.apply, tls.apply_offset, tp_offset i run, put, uncurry]⟩
  case «32» =>
    have e : apply false s i = basic.apply false s i .Size32 := by enter word big room
    obtain ⟨n, run, is, low⟩ := finds
    have v : Is (sized (some n) i.addend) (m.size + i.addend.val) := by
      have := (Is.unsigned n).add a; rwa [is] at this
    have far : ¬ (0 ≤ (sized (some n) i.addend).val ∧ (sized (some n) i.addend).val < 2 ^ 32) := by
      rw [v.val]
      simp only [CoreLink.Patch.Fit.within, SystemLink.reduce, decide_eq_false_iff_not] at over ⊢; norm_num at over ⊢; omega
    cases lld : i.layout.lld with
    | true =>
      have low := low lld
      have size := strict.size rfl lld
      rw [v.val] at far
      omega
    | false =>
      have size : core.option.Option.map_or (basic.apply.closure.Insts.CoreOpsFunctionFnOnceTupleU64I64 false) (some n) 0#i64 i.addend =
          ok (sized (some n) i.addend) := by simp [core.option.Option.map_or, sized, basic.apply.closure.Insts.CoreOpsFunctionFnOnceTupleU64I64, basic.apply.closure.Insts.CoreOpsFunctionFnOnceTupleU64I64.call_once, lift]
      have checks : bald_output_apply_util.check_word32 (sized (some n) i.addend) false = ok (.Err ()) := by
        simp only [bald_output_apply_util.check_word32, Bool.false_eq_true, ite_false, core.convert.num.TryFromU32I64.try_from]
        split
        · omega
        · simp [core.result.Result.is_ok]
      obtain ⟨x, tells⟩ := reported speaks i (toStr "out of range for R_X86_64_SIZE32")
      exact ⟨x, s, by rw [e]; stops [basic.apply, run, size, lld, checks, tells]⟩
  all_goals simp [CoreLink.Patch.Fit.within] at over

#print axioms refused

end Apply
