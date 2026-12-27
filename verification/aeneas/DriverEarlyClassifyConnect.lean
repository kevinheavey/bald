import DriverEarlyClassifyRoutes
import DriverEarlyClassifyControls

/-! The classifier part of the two direct Calls. `same` compares the
per-file section counts of a parsed batch with those passed to Rust.
With ICF off we need no relation on the contents of those headers.
This does not assert a parser correspondence. -/
open Aeneas Aeneas.Std Result bald_elf_finish_resolution
open bald_layout_bin_classify bald_input_types
namespace LinkReference.Equivalence.DriverEarlyClassify
open DriverRouteEvidence.Witness (j1)
open DriverTwicePair.Model (types)

section
variable {σ : Type} [Foreign σ] [Calls σ]
  (par : bald_par.Par) (storage : bald_input_storage.LinkStorage (σ := σ))
  (files : Slice (ObjectFile (σ := σ))) (discarded : Slice (Option (alloc.vec.Vec Bool)))
  (debug : bald_layout_bin_names.DebugOutput)
  (scripts : Option (bald_script_sections.Sections (σ := σ)) × Option (bald_script_sections.Sections (σ := σ)))
  (naming : bald_layout_bin_names.OrphanNaming (σ := σ))

/-- Observe successful Rust returns, retaining both levels of Option. -/
def call (forced : Bool) : Option (Option (PreClass (σ := σ))) :=
  match (classify_all par storage files discarded debug scripts naming forced).match with
  | .ok (.Ok v) => some v
  | _ => none

theorem installed (calls : LinkRoutes.Calls types.types) (us : List SystemLink.ObjectFile)
    (same : files.val.map (fun f => f.sections.val.length) = us.map (·.sections.size))
    (small : count (us.map ofObject) < 8192) :
    let actual := call par storage files discarded debug scripts naming
    let projected := direct (PreClass (σ := σ)) calls
    actual (force j1.finish.icf.isSome (files.val.map headers)) = some none ∧
      projected.classify () us () = some none ∧
      ∀ enabled late, preLayout _ enabled late j1.finish.icf.isSome (files.val.map headers) actual =
        projected.classify () us () := by
  have size : count (files.val.map headers) = count (us.map ofObject) := by
    simpa [count,Function.comp_def,headers,ofObject_size] using congrArg List.sum same
  have off : force j1.finish.icf.isSome (files.val.map headers) = false := by simp [force,icfOff]
  have run := early_return par storage files discarded debug scripts naming _ off (by rwa [size])
  have observed : call par storage files discarded debug scripts naming
      (force j1.finish.icf.isSome (files.val.map headers)) = some none := by
    unfold call
    rw [run]
    rfl
  have step : (direct (PreClass (σ := σ)) calls).classify () us () = some none :=
    directCall _ calls us small
  refine ⟨observed,step,fun enabled late => ?_⟩
  simp only [preLayout,observed,step,ite_self]

/-- The same result for every matching Rust batch of an ordinary direct
read. No assumption about the total or any stage's classify result. -/
theorem ordinary_return (calls : LinkRoutes.Calls types.types) (strip : Bool)
    {fs : CoreLink.Files} {paths : List String} {us : List SystemLink.ObjectFile}
    (domain : DriverGnuDomain.Domain fs (DriverGnuDomain.argv strip paths))
    (read : paths.mapM (fun p => (fs.read p).bind fun b =>
      (SystemLink.ObjectFile.read p b).toOption) = some us)
    (same : files.val.map (fun f => f.sections.val.length) = us.map (·.sections.size)) :
    classify_all par storage files discarded debug scripts naming
      (force j1.finish.icf.isSome (files.val.map headers)) = ok (.Ok none) ∧
    (direct (PreClass (σ := σ)) calls).classify () us () = some none := by
  have bound := (ordinaryReads Unit strip domain read).2.1
  have size : count (files.val.map headers) = count (us.map ofObject) := by
    simpa [count,Function.comp_def,headers,ofObject_size] using congrArg List.sum same
  exact ⟨early_return _ _ _ _ _ _ _ _ (by simp [force,icfOff]) (by omega),
    directCall _ calls us (by omega)⟩

end

open scoped Controls
theorem ordinary_witness (strip : Bool) {fs : CoreLink.Files} {paths : List String}
    {us : List SystemLink.ObjectFile}
    (domain : DriverGnuDomain.Domain fs (DriverGnuDomain.argv strip paths))
    (read : paths.mapM (fun p => (fs.read p).bind fun b =>
      (SystemLink.ObjectFile.read p b).toOption) = some us) :
    ∃ batch : Slice (ObjectFile (σ := Unit)),
      batch.val.map (fun f => f.sections.val.length) = us.map (·.sections.size) ∧
      classify_all .alone () batch (.from [] (by simp)) .Keep (none,none) ()
        (force j1.finish.icf.isSome (batch.val.map headers)) = ok (.Ok none) := by
  obtain ⟨few,bound,_⟩ := ordinaryReads Unit strip domain read
  have small : (us.map (·.sections.size)).sum < 8192 := by
    simpa [count,Function.comp_def,ofObject_size] using
      (show count (us.map ofObject) < 8192 by omega)
  obtain ⟨batch,same⟩ := Controls.realize (us.map (·.sections.size)) (by simpa using few) small
  refine ⟨batch,same,?_⟩
  exact (ordinary_return .alone () batch (.from [] (by simp)) .Keep (none,none) ()
    DriverGnuDomain.MissingPair.Direct.calls strip domain read same).1

#print axioms installed
#print axioms ordinary_return
#print axioms ordinary_witness

end LinkReference.Equivalence.DriverEarlyClassify
