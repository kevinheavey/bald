import LinkReferenceCaptureDisk
import LinkReferenceUnfold
import SystemLinkCompare

/-! Compare the output of a captured link with our plan of the same command. The
plan sees the recorded files only. It fails if it needs any other, so files that were
not recorded cannot decide the verdict. -/
namespace LinkReference.Captured
open CoreLink LinkReference.Command

/-- Keep the plan, with proofs of its reads, before opening the output. -/
structure Prepared (s : Source) (args : List String) where
  state : State
  image : SystemLink.Image
  stage : LinkFinish.Stage
  notes : Notes
  read : Supported s (interpret args : Demand State).spec state
  planned : Supported s (System.plan state.job.unfolded : Demand _).spec (image,stage,notes)

/-- The output `b` has the meaning of our own link of the same files. -/
structure Verified (s : Source) (args : List String) (b : ByteArray) extends Prepared s args where
  agreement : SystemLink.Compare.Agreement image b state.job.folding

/-- The verdict holds wherever the recorded lookups have the recorded results. No other
file on that disk makes a difference. -/
theorem Verified.anywhere (v : Verified s args b) :
    ∃ seen, ∀ disk, Matches s seen disk →
      (interpret args : Demand State).spec.run disk = .ok v.state ∧
      (System.plan v.state.job.unfolded : Demand _).spec.run disk = .ok (v.image,v.stage,v.notes) ∧
      Nonempty (SystemLink.Compare.Agreement v.image b v.state.job.folding) := by
  obtain ⟨xs,hx⟩ := v.read
  obtain ⟨ys,hy⟩ := v.planned
  exact ⟨xs ++ ys,fun disk h => ⟨hx disk (h.restrict (List.subset_append_left xs ys)),
    hy disk (h.restrict (List.subset_append_right xs ys)),⟨v.agreement⟩⟩⟩

def prepare (s : Source) (args : List String) : Try (Prepared s args) := do
  let ⟨state,read⟩ ← (interpret args : Demand State).run s
  if state.job.finish.relocatable then throw (.unsupported "a relocatable file")
  let ⟨(image,stage,notes),planned⟩ ← (System.plan state.job.unfolded : Demand _).run s
  if image.machine != .x86 then throw (.unsupported "expected an x86-64 file")
  return ⟨state,image,stage,notes,read,planned⟩

def judge (p : Prepared s args) (b : ByteArray) : Except Fault (Verified s args b) :=
  match SystemLink.Compare.run p.image b {folds := p.state.job.folding} with
  | .error e => .error (if e.startsWith SystemLink.Compare.noRule then .unsupported e else .wrong e)
  | .ok agreement => .ok ⟨p,agreement⟩

end LinkReference.Captured
