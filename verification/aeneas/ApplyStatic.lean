import ApplyRule

/-! A static image at a fixed address needs no table of the loader. What the
applier looks up there is what it was given. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false

namespace Apply
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-- GNU ld's rules for an executable without a loader, and no jump that goes
through another one. -/
structure Fixed (i : ApplyInput (σ := σ)) : Prop where
  shared : i.layout.shared = false
  pie : i.layout.pie = false
  gnu : i.layout.lld = false
  unapplied : i.layout.unapplied = none
  preempted : i.shared_dyn = none
  routes : i.branch_routes = none
  /-- An undefined weak symbol can have a PLT entry. -/
  defined : i.symbol ≠ 0#i64
  /-- The number of the symbol fits its type. -/
  named : ∃ target, Named i target

/-- The codes whose field holds a value of the symbol, with no table. -/
def plainCodes : List Nat := [1, 2, 4, 10, 11, 12, 13, 14, 15, 18, 23, 24]

omit [Foreign σ] [ForeignCalls σ] in
theorem symbol_number (r : bald_elf_abi.Rela) : ∃ n, bald_elf_abi.Rela.sym r = ok n := by
  have shift : r.r_info >>> 32#i32 = ok ⟨r.r_info.bv >>> 32⟩ := Straight.shr r.r_info 32#i32 (by decide)
  have small : (⟨r.r_info.bv >>> 32⟩ : Std.U64).val < 2 ^ 32 := by
    change (r.r_info.bv >>> 32).toNat < _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := r.r_info.bv.isLt; omega
  obtain ⟨n, run, fits, _⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec ⟨r.r_info.bv >>> 32⟩)
  obtain ⟨u, rfl, _⟩ := fits (by rw [U32.max_eq]; omega)
  exact ⟨u, by simp only [bald_elf_abi.Rela.sym, shift, Straight.shrU64 _ 32#i32 (by decide), show (32#i32).toNat = 32 from rfl, run, core.result.Result.expect, lift, bind_ok, bind_tc_ok]⟩

theorem fixed_finds (s : Slice Std.U8) (i : ApplyInput (σ := σ)) (m : SystemLink.Meaning) (h : Fixed i)
    (symbol : At i.symbol m.symbol) (branch : m.branch = m.symbol) (thread : At i.thread_pointer m.thread)
    {n : Nat} (code : n ∈ plainCodes) : Finds s i m n := by
  have tls : tls.tls_symbol i = ok i.symbol := by
    obtain ⟨r, run⟩ := symbol_number i.rela
    simp only [tls.tls_symbol, run, bald_input_types.InputSectionId.impl.file, bald_input_types.SymbolId.from_u32, bald_input_types.InputSymbolId.new,
      bald_output_apply_types.RelocationLayout.tls_symbol, h.defined, bind_ok, bind_tc_ok, ite_false]
  have fills : basic.loader_fills i = ok false := by simp only [basic.loader_fills, h.shared, Bool.false_eq_true, ite_false]
  have nonzero : (i.symbol != 0#i64) = true := by simpa using h.defined
  have target : basic.branch_target i = ok i.symbol := by
    simp only [basic.branch_target, nonzero, ApplyInput.preemptible_plt_target, h.preempted, ite_true]
  have straight : basic.threaded_jump i i.symbol = ok none := by
    simp only [basic.threaded_jump, h.routes, core.option.Try.branch, core.option.FromResidual.from_residual, lift, bind_ok, bind_tc_ok, ite_self]
  simp only [plainCodes, List.mem_cons, List.not_mem_nil, or_false] at code
  rcases code with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, symbol⟩
    simp only [bald_output_apply_types.RelocationLayout.applied_symbolic_word, h.unapplied, core.option.Option.is_some_and, bind_ok, bind_tc_ok,
      Bool.false_eq_true, ite_false]
  · exact ⟨_, fills, target, straight, symbol⟩
  · exact ⟨_, fills, target, straight, by rw [branch]; exact symbol⟩
  · refine ⟨?_, symbol⟩
    obtain ⟨_, _, _, file, sym, new⟩ := h.named
    simp only [bald_output_apply_types.RelocationLayout.symbolic_rela_word, file, sym, new, h.pie, bald_input_types.InputSectionId.impl.section,
      bald_input_types.SectionId.index, lift, bind_ok, bind_tc_ok, Bool.false_eq_true, ite_false]
  iterate 5 exact symbol
  · exact ⟨_, tls, symbol, thread⟩
  · exact ⟨_, tls, symbol, thread⟩
  · exact ⟨i.symbol, by simp only [h.gnu, ApplyInput.preemptible_ifunc_target, h.preempted, Bool.false_eq_true, ite_false], symbol⟩

#print axioms fixed_finds

end Apply
