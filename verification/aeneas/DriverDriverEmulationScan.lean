import DriverDriverEmulation

/-! Both tests in the actual selected_pe_override closure matter. With a
PE default the test is for -m. Otherwise even a bare PE name (including
one with gld stripped) could start a second, grouped scan. Proving both
tests false on every raw word avoids any assumption on option arities. -/
open Aeneas Aeneas.Std Result bald_args_types
namespace LinkReference.Equivalence.DriverDriverEmulation
open bald_driver_options bald_args_types.bald_args_pe_gnu
open scan.selected_pe_override.closure.Insts
open core.iter.traits.iterator

attribute [local implicit_reducible] Str

def QuietAt (origin : ProgramDriver) (w : Str) : Prop :=
  ∀ pe, CoreOpsFunctionFnTupleShared3Shared4StrBool.call (pe, origin) w = ok false

abbrev Quiet := QuietAt .Gnu

variable {σ : Type} [bald_args_types.Foreign σ] {args : Slice Str}

theorem noOverrideAt {origin : ProgramDriver} (h : ∀ w ∈ args.val, QuietAt origin w) (pe : Bool) :
    scan.selected_pe_override origin args pe = ok none := by
  obtain ⟨j,empty⟩ := IteratorStream.findOn (IteratorSliceIter Str)
    CoreOpsFunctionFnMutTupleShared3Shared4StrBool (pe,origin) (fun _ => false)
    (IteratorStream.slice args) (by
      intro w hw
      simp [CoreOpsFunctionFnMutTupleShared3Shared4StrBool.call_mut,h w hw pe])
  simp [scan.selected_pe_override,core.slice.Slice.iter,core.slice.iter.IteratorSliceIter.any,
    Iterator.any.default,empty,uncurry]

theorem retainedAt {origin : ProgramDriver} (h : ∀ w ∈ args.val, QuietAt origin w) (em : Emulation) :
    em.overridden origin args = ok em := by
  have no (pe) : scan.selected_emulation origin args pe = ok none := by
    simp [scan.selected_emulation,noOverrideAt h,core.option.Try.branch,
      core.option.FromResidual.from_residual]
  simp [Emulation.overridden,Emulation.is_pe,core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default,Emulation.Insts.CoreCmpPartialEqEmulation.eq,no,
    core.option.Option.map_or]

theorem noOverride (h : ∀ w ∈ args.val, Quiet w) (pe : Bool) :
    scan.selected_pe_override .Gnu args pe = ok none := noOverrideAt h pe

theorem retained (h : ∀ w ∈ args.val, Quiet w) (em : Emulation) :
    em.overridden .Gnu args = ok em := retainedAt h em

theorem ordinary (h : ∀ w ∈ args.val, Quiet w) :
    emulation .Gnu (some bfd) args false none = ok .Other ∧
    (do let e ← emulation .Gnu (some bfd) args false none; e.is_pe) = ok false := by
  have first : emulation .Gnu (some bfd) args false none = ok .Other := by
    simp [emulation,machine,retained h]
  exact ⟨first,by simp [first,Emulation.is_pe,core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default,Emulation.Insts.CoreCmpPartialEqEmulation.eq]⟩

theorem environment (h : ∀ w ∈ args.val, Quiet w) :
    emulation .Gnu (some bfd) args false (some (toStr "i386pe")) = ok .I386Pe ∧
    Emulation.I386Pe.is_pe = ok true := by
  have strip : core.str.Str.strip_prefix core.str.pattern.PatternStr (toStr "i386pe") (toStr "gld") =
      ok none := by
    simp [core.str.Str.strip_prefix,core.str.pattern.width]
    decide +kernel
  constructor
  · simp [emulation,strip,lift,core.option.Option.unwrap_or,Emulation.named,retained h]
  · simp [Emulation.is_pe,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
      Emulation.Insts.CoreCmpPartialEqEmulation.eq,Discriminant.read_discriminant,Emulation.read_discriminant]

#print axioms noOverride
#print axioms retained
#print axioms ordinary
#print axioms environment
end LinkReference.Equivalence.DriverDriverEmulation
