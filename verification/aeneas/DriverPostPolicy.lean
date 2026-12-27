import ElfPartialPolicy

/-! Functional translation of the partial-link check. The external
format and root checks may do anything on their branch. -/
open Aeneas Aeneas.Std Result bald_elf_partial_policy
namespace DriverPostPolicy
open bald_args_elf
variable {σ : Type} [Foreign σ]

theorem nonrelocatable (k : OutputKind) (h : k ≠ .Relocatable) :
    OutputKind.is_relocatable k = ok false := by
  cases k <;> first | rfl | exact (h rfl).elim

theorem validateFinal [Calls σ] (a : LinkArgs (σ := σ)) (r : bald_resolve_types.Resolution (σ := σ))
    (u : Slice (bald_script_name.Name (σ := σ))) (arch : bald_elf_types.Arch)
    (h : a.elf.output_kind ≠ .Relocatable) :
    validate a r u arch = ok (.Ok ()) := by
  unfold validate
  rw [nonrelocatable _ h]
  simp only [bind_ok, Bool.false_eq_true, ite_false]

theorem defaults :
    OutputKind.resolve false false false = ok (some .Executable) ∧
    ∃ d : DynamicArgs (σ := σ), DynamicArgs.Insts.CoreDefaultDefault.default = ok d ∧
      d.version_exports_section = none ∧ d.version_script = none := by
  refine ⟨rfl, ?_⟩
  simp [DynamicArgs.Insts.CoreDefaultDefault.default, Bsymbolic.Insts.CoreDefaultDefault.default,
    core.default.DefaultBool.default, core.option.Option.Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default]

#print axioms nonrelocatable
#print axioms validateFinal
#print axioms defaults
end DriverPostPolicy
