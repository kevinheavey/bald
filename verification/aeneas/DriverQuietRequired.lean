import DriverQuietRequiredImpl

/-! The empty --require-defined path of required.rs. The two searches
start on an empty iterator. No DSO, header assignment, diagnostic or
definition callback has to satisfy any law. -/
open Aeneas Aeneas.Std Result
namespace DriverQuietRequired
open bald_dso_selection_policy
open required (RequiredSymbols)

private theorem no_match {P : Type} (pred : core.ops.function.FnMut P String Bool)
    (p : P) (s : Slice String) (empty : s.val = []) :
    core.slice.iter.IteratorSliceIter.any pred ⟨s,0⟩ p = ok (false,⟨s,0⟩) := by
  unfold core.slice.iter.IteratorSliceIter.any core.iter.traits.iterator.Iterator.any.default
    core.iter.traits.iterator.Iterator.find.default
  rw [loop.eq_1]
  simp [core.slice.iter.IteratorSliceIter.next,empty]

variable {σ : Type} [Foreign σ] [Calls σ]

/-- The constructor takes neither deferral path, for every output kind. -/
theorem early (elf : bald_args_elf.ElfArgs (σ := σ)) (dsos : Slice (bald_dynamic.SharedObject (σ := σ)))
    (empty : elf.dynamic.require_defined.val = []) :
    RequiredSymbols.new elf dsos = ok ⟨elf.dynamic.require_defined.deref,none,false⟩ ∧
    (RequiredSymbols.new elf dsos >>= RequiredSymbols.early) = ok (Slice.new String) := by
  have nil_ : elf.dynamic.require_defined.deref.val = [] := by simp [alloc.vec.Vec.deref,empty]
  have built : RequiredSymbols.new elf dsos = ok ⟨elf.dynamic.require_defined.deref,none,false⟩ := by
    unfold RequiredSymbols.new
    cases kind : elf.output_kind <;>
      simp [core.slice.Slice.iter,no_match _ _ _ nil_,bald_args_elf.OutputKind.is_relocatable,core.bool.Bool.then]
  refine ⟨built,?_⟩
  rw [built]
  simp only [bind_tc_ok]
  exact congrArg ok ((Slice.eq_iff _ _).mpr nil_ : elf.dynamic.require_defined.deref = Slice.new String)

/-- The implementation's slice test precedes even recovering_errors.
The provider closure and the automatic-header bit are arbitrary. -/
theorem check {P : Type} (provider : core.ops.function.FnMut P (Slice Std.U8) Bool)
    (names : Slice String) (res : bald_resolve_types.Resolution (σ := σ))
    (automatic : Bool) (p : P) (diag : bald_args_diagnostics.Diagnostics (σ := σ))
    (empty : names.val = []) :
    required.check provider names res automatic p diag = ok (.Ok ()) := by
  simp [required.check,core.slice.Slice.is_empty,Slice.length,empty]

#print axioms early
#print axioms check
end DriverQuietRequired
