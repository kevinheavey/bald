import LinkReferenceCaptureRecord
import LinkReferenceUnfold
import SystemLinkCompare

/-! Compare the output of a captured link with our plan of the same command. The
plan sees the recorded files only. It fails if it needs any other, so files that were
not recorded cannot decide the verdict. -/
namespace LinkReference.Captured
open CoreLink LinkReference.Command

/-- Why there is no agreement. Only `wrong` speaks against the linker. -/
inductive Fault where
  | wrong (reason : String)
  | unsupported (reason : String)
  /-- The capture is damaged or incomplete. -/
  | evidence (reason : String)
  | usage (reason : String)

/-- The output `b` has the meaning of our own link of the same files. -/
structure Verified (disk : Files) (args : List String) (b : ByteArray) where
  state : State
  plan : Planned
  image : SystemLink.Image
  read : (interpret args : Snapshot State).run disk = .ok state
  planned : (state.job.unfolded.prepare : Snapshot Planned).run disk = .ok plan
  system : plan.image = .system image
  agreement : SystemLink.Compare.Agreement image b state.job.folding

/-- The verdict holds wherever the recorded lookups have the recorded results. No other
file on that disk makes a difference. -/
def Verified.anywhere {directory : String} {table : Table} {args : List String} {b : ByteArray} {disk : Files}
    (v : Verified (files directory table) args b) (same : Matches directory table disk) : Verified disk args b :=
  {v with
    read := Snapshot.steady _ same.within v.read
    planned := Snapshot.steady _ same.within v.planned}

/-- A plan fails for lack of support, or because the record is incomplete. -/
private def planning (e : String) : Fault :=
  if e.startsWith Files.unknown then .evidence e else .unsupported e

private def comparing (e : String) : Fault :=
  if e.startsWith SystemLink.Compare.noRule then .unsupported e else .wrong e

def judge (disk : Files) (args : List String) (b : ByteArray) : Except Fault (Verified disk args b) :=
  match read : (interpret args : Snapshot State).run disk with
  | .error e => .error (planning e)
  | .ok state =>
    match planned : (state.job.unfolded.prepare : Snapshot Planned).run disk with
    | .error e => .error (planning e)
    | .ok plan =>
      match system : plan.image with
      | .static _ => .error (.unsupported "a static program")
      | .system image =>
        if image.machine != .x86 || image.plan.options.alone then
          .error (.unsupported "expected an x86-64 file with a dynamic loader")
        else match SystemLink.Compare.run image b {folds := state.job.folding} with
          | .error e => .error (comparing e)
          | .ok agreement => .ok ⟨state,plan,image,read,planned,system,agreement⟩

end LinkReference.Captured
