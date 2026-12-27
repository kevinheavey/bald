import DriverHeaderNoteInputs

namespace DriverHeaderNote
open LinkReference LinkReference.Equivalence DriverGnuDomain
open BaldStage CoreLink Command

private theorem runBind {α β : Type} (x : Snapshot α) (f : α → Snapshot β) (disk : Files) :
    (x >>= f).run disk = (x.run disk).bind (fun a => (f a).run disk) := rfl

/-- The extra driver check for a misplaced flavor option succeeds on
the domain. Removing it gives the plain GNU call used by Arguments. -/
theorem gnu {disk args} (domain : Domain disk args) :
    (LinkReference.Command.interpret args : Snapshot _).run disk =
    (inv.interpret args : Snapshot _).run disk := by
  obtain ⟨strip,paths,rfl,h⟩ := domain
  have d : Domain disk (argv strip paths) := ⟨strip,paths,rfl,h⟩
  have success := congrArg (fun q : Snapshot _ => q.run disk) (DriverStripParity.parsed d)
  change (inv.interpret _ : Snapshot _).run disk = .ok _ at success
  rw [DriverGnuDomain.interpret d] at success ⊢
  rw [LinkReference.Command.interpret,expandPlain .gnu 15 (responseFree d)]
  rw [runBind] at success
  obtain ⟨s,parsed,rest⟩ := CoreLink.bind_ok.mp success
  change ((CoreLink.Disk.lift (LinkReference.Command.parse defaults (argv strip paths) >>= State.finish) :
    Snapshot _) >>= fun a => do absent a.separate; pure a).run disk = _
  simp only [runBind,parsed,Except.bind]
  split at rest
  · cases rest
  · rename_i notFlavor
    simp only [notFlavor]; rfl

theorem settings {disk args x xs} (domain : Domain disk args) (read : Arguments disk args x xs) :
    x.finish.buildId = none ∧ x.finish.package = none := by
  obtain ⟨state,_,_,run,_,same,_⟩ := read
  exact options domain ((gnu domain).symm.trans run) same

theorem handed {disk args j x} (domain : Domain disk args) (hands : HandsFor .gnu disk args j)
    (same : SameOptions x j) : x.finish.buildId = none ∧ x.finish.package = none := by
  obtain ⟨_,_,run,_⟩ := hands
  exact options domain ((gnu domain).symm.trans run) same

#print axioms gnu
#print axioms settings
#print axioms handed
end DriverHeaderNote
