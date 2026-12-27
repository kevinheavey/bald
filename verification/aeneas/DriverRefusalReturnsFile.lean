import CollectedUses

/-! The per-file candidate scan and section loop both return normally. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace LinkReference.Equivalence.DriverRefusalReturns
open bald_undefined_diagnose bald_undefined_collect
open bald_input_types (GlobalId ObjectFile)
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem scan {gs : Slice GlobalId} {candidate : Slice Bool}
    (bounds : ∀ g ∈ gs.val, (show Std.U32 from g).val < candidate.val.length)
    (xs : List GlobalId) (i : Nat) (rest : gs.val.drop i = xs) :
    ∃ result, core.iter.traits.iterator.Iterator.find.default
      (core.iter.traits.iterator.IteratorSliceIter GlobalId)
      names_candidate.closure.Insts.CoreOpsFunctionFnMutTupleShared3GlobalIdBool
      ⟨gs,i⟩ candidate = ok result := by
  induction xs generalizing i with
  | nil =>
    have next := LoopRounds.noItem gs i rest
    exact ⟨(none,⟨gs,i⟩),by rw [core.iter.traits.iterator.Iterator.find.default,loop.eq_1]; simp [next]⟩
  | cons g xs ih =>
    obtain ⟨next,tail,mem⟩ := LoopRounds.item gs i g xs rest
    have inside := bounds g mem
    have lookup : Slice.index_usize candidate (UScalar.cast .Usize (show Std.U32 from g)) =
        ok candidate.val[(show Std.U32 from g).val] := indexed (by simp [inside])
    have call : names_candidate.closure.Insts.CoreOpsFunctionFnMutTupleShared3GlobalIdBool.call_mut
        candidate g = ok (candidate.val[(show Std.U32 from g).val],candidate) := by
      simp [names_candidate.closure.Insts.CoreOpsFunctionFnMutTupleShared3GlobalIdBool.call_mut,
        GlobalId.index,lookup]
    obtain ⟨r,run⟩ := ih (i+1) tail
    unfold core.iter.traits.iterator.Iterator.find.default at run ⊢
    rw [loop.eq_1]
    cases b : candidate.val[(show Std.U32 from g).val] with
    | false => exact ⟨r,by simp [next,call,b,run]⟩
    | true => exact ⟨(some g,⟨gs,i+1⟩),by simp [next,call,b]⟩

/-- The section budget counts both live sites and dead global IDs. -/
def SectionStep (inputs : Inputs (σ := σ)) (file : Std.Usize) (obj : ObjectFile (σ := σ)) : Prop :=
  ∀ sec : Std.Usize, sec.val < obj.sections.val.length → ∀ found : Uses,
    found.1.val.length + found.2.val.length ≤ sec.val →
    ∃ out, section_references inputs (true,none) (file,obj) sec found = ok out ∧
      out.1.val.length + out.2.val.length ≤ sec.val + 1

private theorem sections {inputs : Inputs (σ := σ)} {file : Std.Usize} {obj : ObjectFile (σ := σ)}
    (step : SectionStep inputs file obj) (n : Nat) :
    ∀ (a b : Std.Usize) (v : Uses), b.val ≤ obj.sections.val.length → b.val - a.val = n →
      v.1.val.length + v.2.val.length ≤ a.val →
      ∃ out, file_references_loop inputs obj ⟨a,b⟩ inputs.script inputs.ld_lld inputs.need_dead
        inputs.debug true none file v = ok out := by
  induction n with
  | zero =>
    intro a b v _ left _
    have finish := LoopRounds.noNumber a b (by omega)
    exact ⟨v,LoopRounds.last (by cases v; simp [file_references_loop.body,finish])⟩
  | succ n ih =>
    intro a b v high left budget
    obtain ⟨j,val,next⟩ := LoopRounds.number a b (by omega)
    obtain ⟨w,ran,size⟩ := step a (by omega) v budget
    obtain ⟨out,run⟩ := ih j b w high (by omega) (by omega)
    refine ⟨out,?_⟩
    rw [file_references_loop,LoopRounds.more (y := (⟨j,b⟩,w))
      (by simp [file_references_loop.body,next,ran])]
    exact run

theorem fileReturn {inputs : Inputs (σ := σ)} {file : Std.Usize} {obj : ObjectFile (σ := σ)}
    {gs : Slice GlobalId} (row : inputs.file_globals.val[file.val]? = some gs)
    (bounds : ∀ g ∈ gs.val, (show Std.U32 from g).val < inputs.candidate.val.length)
    (step : SectionStep inputs file obj) :
    ∃ out, file_references inputs (true,none) file obj = ok out := by
  obtain ⟨⟨o,it⟩,searched⟩ := scan bounds gs.val 0 rfl
  have search : names_candidate inputs.file_globals inputs.candidate file = ok o.isSome := by
    simp [names_candidate,indexed row,core.slice.Slice.iter,core.slice.iter.IteratorSliceIter.any,
      core.iter.traits.iterator.Iterator.any.default,searched]
  simp only [file_references,search,bind_ok]
  split
  · exact sections step obj.sections.val.length _ _ _ (by simp) rfl (by simp)
  · exact ⟨_,rfl⟩

#print axioms fileReturn
end LinkReference.Equivalence.DriverRefusalReturns
