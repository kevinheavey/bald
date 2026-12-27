import ApplyX86.Funs

/-! The error path for an ordinary link always returns an error. The SIZE
handler passes the file, section and 32-bit symbol from the input row to the
layout query. -/
open Aeneas Aeneas.Std Result Direct
open Direct.bald_input_types
namespace LinkReference.Dispatch
set_option linter.concreteInstances false
set_option maxHeartbeats 2000000

theorem rangeError (i : ApplyInput) (msg : Str) :
    ApplyInput.impl.range_error false i msg = ok (.Err .range) := by
  simp [ApplyInput.impl.range_error, InputSectionId.impl.section,
    SectionId.impl.index, bald_output_apply_x86_64_errors.range_error,
    bald_output_apply_x86_64_errors.located_reloc_err]

theorem symbol (n : Std.U32) :
    SymbolId.impl.from_usize_unchecked (UScalar.cast .Usize n) = ok n := by
  have cast : UScalar.cast .U32 (UScalar.cast .Usize n) = n := by
    rw [UScalar.eq_equiv]
    scalar_tac
  -- The checked translation also asserts that the widened symbol fits.
  have valid : massert (UScalar.cast .Usize n <= UScalar.cast .Usize core.num.U32.MAX) = ok () ∧
      UScalar.cast .U32 (UScalar.cast .Usize n) = n := by
    have fits : n.val ≤ Std.U32.rMax := Nat.le_of_lt_succ n.hmax
    exact ⟨by simp [massert, fits], cast⟩
  simp only [SymbolId.impl.from_usize_unchecked, lift, valid, bind_ok]

theorem noSymbolic (i : ApplyInput) (pie : i.layout.pie = false) :
    bald_output_apply_types.RelocationLayout.impl.symbolic_rela_word32
      i.layout i.obj i.resolution i.job i.sym_idx = ok false := by
  simp [bald_output_apply_types.RelocationLayout.impl.symbolic_rela_word32,pie]

theorem noUnapplied (i : ApplyInput) (none : i.layout.unapplied = Option.none) :
    bald_output_apply_types.RelocationLayout.impl.applied_symbolic_word
      i.layout i.obj i.resolution i.job i.sym_idx = ok false := by
  simp [bald_output_apply_types.RelocationLayout.impl.applied_symbolic_word,none,
    core.option.Option.is_some_and]

theorem size (i : ApplyInput) (n : Std.U32)
    (ix : i.sym_idx = UScalar.cast .Usize n) :
    basic.size i = bald_output_apply_types.RelocationLayout.impl.size_in_place
      i.layout i.obj i.resolution i.job.section.section
      ⟨i.job.section.file, n⟩ := by
  simp [basic.size,InputSectionId.impl.section,InputSectionId.impl.file,ix,
    symbol,InputSymbolId.impl.new]

theorem noPreemption (i : ApplyInput) (s : Std.I64) (none : i.shared_dyn = Option.none) :
    ApplyInput.impl.preemptible_plt_target i s = ok s := by
  simp only [ApplyInput.impl.preemptible_plt_target,none]

/-- The Rust fallback looks up a PLT address for an unresolved PLT32
site only. If this is a static layout it must leave the address unchanged,
even when the symbol number does not designate a global. -/
def FilePresent (i : ApplyInput) :=
  ∃ row, i.resolution.file_globals.val[(UScalar.cast .Usize i.job.section.file).val]? = some row

theorem noPlt (i : ApplyInput) (present : FilePresent i) (empty : i.layout.dynamic = none) :
    bald_output_apply_routing.plt_address i.obj i.resolution i.layout i.job i.sym_idx =
      ok none := by
  obtain ⟨row, get⟩ := present
  simp at get
  cases h : Usize.checked_sub i.sym_idx i.obj.first_global with
  | none =>
    simp [bald_output_apply_routing.plt_address,h,lift,core.option.Try.branch,core.option.FromResidual.from_residual]
  | some j =>
    simp [bald_output_apply_routing.plt_address,h,lift,core.option.Try.branch,
      InputSectionId.impl.file,FileId.impl.index,alloc.vec.Vec.index_usize,get,
      core.slice.Slice.get,empty,core.option.Option.as_ref,core.option.FromResidual.from_residual]
    cases row.val[j.val]? <;> simp

end LinkReference.Dispatch
