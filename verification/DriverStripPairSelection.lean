import DriverDomainOpen
import DriverStripParity

/-! When preparation gives direct arguments in GNU order, toggling -s
preserves selection, including any opening or selection error. -/
namespace LinkReference.Equivalence.DriverStripPair
open CoreLink DriverGnuDomain DriverStripParity DriverDomainOpen LinkEvaluate

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

variable {disk : Files} {ps : List String} {xs : List Entry}
  {src : ScriptSource.State} {o : SystemLink.Options}

private theorem edits (ps : List String) (o : SystemLink.Options) (disk : Files) :
    edit disk ⟨(state true ps).job.finish,o⟩ = edit disk ⟨(state false ps).job.finish,o⟩ := by
  funext p
  unfold edit SystemLink.Finish.edit
  rfl

theorem selection (member : Domain disk (argv false ps))
    (prepared : (job false ps >>= DriverStripParity.prepare).run disk = .ok (src,o))
    (args : src.files = arguments xs) (names : xs.map Prod.fst = ps) (gnu : o.lazy = false) :
    (job true ps >>= System.program).run disk = (job false ps >>= System.program).run disk := by
  have direct : ∀ p ∈ xs.map Prod.fst, Direct disk p := names.symm ▸ directOfDomain member
  have same : go (System.gathered (state true ps).job src o) disk =
      go (System.gathered (state false ps).job src o) disk := by
    rw [go_is,go_is,gathered _ _ _ gnu (by rfl) args direct,
      gathered _ _ _ gnu (by rfl) args direct,edits]
  rw [exactJob member] at prepared
  change (DriverStripParity.prepare (state false ps).job).run disk = .ok (src,o) at prepared
  unfold DriverStripParity.prepare at prepared
  obtain ⟨⟨source,text⟩,read_,rest⟩ := bind_ok.mp prepared
  obtain ⟨machine,target,rest⟩ := bind_ok.mp rest
  obtain ⟨opts,setting,done⟩ := bind_ok.mp rest
  change Except.ok (ε := String) (source,opts) = .ok (src,o) at done
  cases done
  have opened : go (System.opened (state true ps).job) disk =
      go (System.opened (state false ps).job) disk := by
    rw [← go_is] at read_ target setting
    unfold System.opened
    simp only [DriverStripParity.read,DriverStripParity.settings,go_bind,read_,ok_bind,target,setting,same]
    rfl
  rw [exactJob member,exactJob member]
  change (System.program (state true ps).job : Snapshot _).run disk =
    (System.program (state false ps).job : Snapshot _).run disk
  rw [← go_is,← go_is (System.program (state false ps).job)]
  unfold System.program
  rw [go_bind,opened,go_bind (System.opened (state false ps).job)]
  rfl

#print axioms selection
end LinkReference.Equivalence.DriverStripPair
