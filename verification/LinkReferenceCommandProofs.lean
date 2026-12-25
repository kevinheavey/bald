import LinkReferenceCommand
import SystemLinkScriptProofs

/-! What a successful run of the command says about its output, for
links that leave relocations to a loader or to the program itself.
LinkReferenceEquivalence has the corresponding result for static
executables. -/
namespace LinkReference.Command
open CoreLink (Disk Files Snapshot)

/-- The output means what SystemLink.Facts states about the planned
image. The last stage only adds to it. Files are fixed during a link. -/
theorem system_sound {files : Files} {args : List String} {s : State} {j : Job} {x : SystemLink.Image}
    {p : Planned} {b : ByteArray}
    (read : (interpret args : Snapshot State).run files = .ok s)
    (names : (s.job.retained : Snapshot Job).run files = .ok j)
    (planned : (j.prepare : Snapshot Planned).run files = .ok p) (system : p.image = .system x)
    (ok : (link args : Snapshot ByteArray).run files = .ok b) :
    ∃ own, SystemLink.Sound x own ∧ LinkFinish.Extends own b := by
  have steps : (link args : Snapshot ByteArray).run files =
      ((interpret args : Snapshot State).run files >>= fun s =>
        (s.job.retained : Snapshot Job).run files >>= fun j => (j.prepare : Snapshot Planned).run files >>= fun p =>
          (Disk.lift (p.build fixedBytes) : Snapshot LinkFinish.Outcome).run files >>= fun x => .ok x.file) := rfl
  rw [steps,read] at ok
  simp only [Bind.bind,Except.bind,names,planned] at ok
  cases h : p.build fixedBytes with
  | error => rw [h] at ok; cases ok
  | ok y =>
    rw [h] at ok
    cases ok
    unfold Planned.build at h
    rw [system] at h
    obtain ⟨own,fresh,ran⟩ := LinkEdit.bind_read h
    exact ⟨own,SystemLink.link_sound (SystemLink.Meaning.emit_same fresh),LinkFinish.Stage.run_extends ran⟩

end LinkReference.Command
