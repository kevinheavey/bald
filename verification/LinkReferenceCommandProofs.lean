import LinkReferenceCommand
import SystemLinkProofs

/-! What a successful run of the command says about its output, for
links that leave relocations to a loader or to the program itself.
LinkReferenceEquivalence has the corresponding result for static
executables. -/
namespace LinkReference.Command
open CoreLink (Disk Files Snapshot)

/-- The output means what SystemLink.Facts states about the planned
image. Files are fixed during a link. -/
theorem system_sound {files : Files} {args : List String} {s : State} {x : SystemLink.Image}
    {w : List String} {b : ByteArray}
    (read : (interpret args : Snapshot State).run files = .ok s)
    (planned : (s.job.prepare : Snapshot (Image × List String)).run files = .ok (.system x,w))
    (ok : (link args : Snapshot ByteArray).run files = .ok b) : SystemLink.Sound x b := by
  have steps : (link args : Snapshot ByteArray).run files =
      ((interpret args : Snapshot State).run files >>= fun s =>
        (s.job.prepare : Snapshot (Image × List String)).run files >>= fun x =>
          (Disk.lift x.1.fresh : Snapshot ByteArray).run files) := rfl
  rw [steps,read] at ok
  simp only [Bind.bind,Except.bind,planned] at ok
  change (Disk.lift x.emit : Snapshot ByteArray).run files = .ok b at ok
  apply SystemLink.link_sound
  cases h : x.emit with
  | error => rw [h] at ok; cases ok
  | ok => rw [h] at ok; cases ok; rfl

end LinkReference.Command
