import LinkDemandObjects
import LinkPipeline

/-! Compose selective repair with the reviewed native dispatch and
single-output rollback paths. A version tags the installed file with
its source and SIZE bit. These tags require separate cache admission. -/
namespace LinkDemand.Visibility
open LinkLayout Relr.Store LinkObjects.Production.Pipeline

structure Version where
  plan : Snapshot
  flag : Bool
  image : Image

abbrev Request := LinkRollback.Request Version

def Ready (old : Option Version) :=
  ∀ v, old = some v → History v.plan v.flag v.image

/-- Other producers can update headers, symbols and unused bytes.
Their writes must be disjoint from the live fields. -/
def Installed (v : Version) (i : Image) :=
  ∃ ws : List Write, v.image = {i with bytes := queue i.bytes ws} ∧
    ∀ f ∈ v.plan.fields, ∀ w ∈ ws, w.offset + w.bytes.length ≤ f.file ∨ f.file + f.width ≤ w.offset

private theorem installed {v : Version} {i : Image}
    (result : History v.plan v.flag i) (writes : Installed v i) :
    History v.plan v.flag v.image := by
  obtain ⟨ws,eq,apart⟩ := writes
  rw [eq]
  exact .frame result _ (fun f m => read_frame i.bytes ws _ _ (apart f m))

/-- Successful reconstruction follows the actual backend result. A fast
producer uses the visible predecessor. Full expansion can start anew,
including after a withdrawal. Failed candidates have no obligations. -/
structure Producer (old : Option Version) (r : Request) (calls : Calls) : Prop where
  status : r.commit = true ↔ calls.runtime.getLast? = some .success
  fast : r.commit → calls.answer = .success →
    ∃ v w i, old = some v ∧ r.new.flag = v.flag ∧
      execute v.plan r.new.plan v.flag w v.image = some i ∧ Installed r.new i
  full : r.commit → calls.answer = .decline →
    ∃ x l lld len i, Elf.build x l lld len [] = some r.new.plan ∧
      r.new.flag = Mir.readFlag (Mir.writeFlag (summary x.codes)) ∧
      fresh r.new.plan.length r.new.plan.fields = some i ∧ Installed r.new i

private theorem produced {old : Option Version} {r : Request} {calls : Calls}
    (ready : Ready old) (makes : Producer old r calls) (done : r.commit) :
    History r.new.plan r.new.flag r.new.image := by
  have linked := (calls.success (makes.status.mp done)).1
  rcases (calls.producer linked).2 with ⟨fast,_,_⟩ | ⟨full,_,_,_⟩
  · obtain ⟨v,w,i,before,flag,patched,writes⟩ := makes.fast done fast
    apply installed _ writes
    rw [flag]
    exact commit (ready v before) patched
  · obtain ⟨x,l,lld,len,i,made,flag,linked,writes⟩ := makes.full done full
    apply installed _ writes
    rw [flag]
    exact Elf.cold_history made linked

/-- Preserve the real predecessor at every step. Interference and
filesystem errors are allowed when rollback still succeeds. -/
inductive Installs : Option Version → List Request → Option Version → Prop
  | nil {old} : Installs old [] old
  | step {old r calls change rs last}
      (makes : Producer old r calls) (stable : LinkRollback.Good old r)
      (ok : (LinkRollback.finish old r change).failed = false)
      (later : Installs (LinkRollback.finish old r change).visible rs last) :
      Installs old (r :: rs) last

private theorem preserve {old last rs} (steps : Installs old rs last) (ready : Ready old) :
    LinkRollback.Clean old rs ∧ LinkRollback.run old rs = last ∧ Ready last := by
  induction steps with
  | nil => exact ⟨trivial,rfl,ready⟩
  | @step old r calls change rs last makes stable ok _ ih =>
    rw [LinkRollback.finish_ok stable change ok] at ih
    have next : Ready (LinkRollback.finish old r .quiet).visible := by
      rw [LinkRollback.finish_exact stable]
      intro v hit
      cases done : r.commit with
      | true =>
        simp [done] at hit
        cases hit
        exact produced ready makes done
      | false =>
        cases used : r.reuse with
        | true => simp [done,LinkRollback.initial,used] at hit
        | false => exact ready v (by simpa [done,LinkRollback.initial,used] using hit)
    obtain ⟨clean,same,final⟩ := ih next
    exact ⟨⟨stable,clean⟩,same,final⟩

/-- The newest commit or consuming failure determines visibility.
Every visible result supports a subsequent patch and agrees with a
successful fresh reconstruction on its live bytes. -/
theorem visible {old last rs} (steps : Installs old rs last) (ready : Ready old) :
    last = (rs.reverse.findSome? LinkRollback.action).getD old ∧
    ∀ v, last = some v → History v.plan v.flag v.image ∧ Tracks v.plan v.flag ∧
      ∃ clean, fresh v.plan.length v.plan.fields = some clean ∧
        ∀ f ∈ v.plan.fields, read v.image.bytes f.file f.width = read clean.bytes f.file f.width := by
  obtain ⟨ok,run,final⟩ := preserve steps ready
  refine ⟨run.symm.trans (LinkRollback.history old rs ok),?_⟩
  intro v seen
  have past := final v seen
  exact ⟨past,past.fresh_result⟩

end LinkDemand.Visibility
