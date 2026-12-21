import LinkDeltaHistory
import LinkDeltaImage

/-! Incremental ordinary and runtime links from raw request bytes. The
old file may even be from a different profile. Recompute placement and
live inputs, validate any binding hits, then update the file selectively.
No validation of equality to a fresh link occurs on the repair path. -/
namespace LinkDelta.Static
open LinkObjects LinkPlan LinkReference Relr.Elf

inductive Mode where
  | ordinary | runtime

structure Edit where
  request : Request
  mode : Mode
  external : Cache := []

def Edit.fresh (e : Edit) : ResultOf ByteArray :=
  match e.mode with
  | .ordinary => LinkReference.link e.request
  | .runtime => Runtime.link e.request

def Edit.image (e : Edit) : ResultOf Runtime.Image :=
  match e.mode with
  | .ordinary => do
    let j ← LinkReference.prepare e.request
    return ⟨j.source,layout j,directory j,[]⟩
  | .runtime => Runtime.prepare e.request

def Edit.error (e : Edit) : String :=
  match e.mode with
  | .ordinary => "unrepresentable layout or relocation"
  | .runtime => "unrepresentable runtime layout or relocation"

def Edit.validate (e : Edit) (x : Runtime.Image) (b : ByteArray) : ResultOf Unit :=
  match e.mode with
  | .ordinary => .ok ()
  | .runtime => need (Frames.check x.ranges b) "unwind table failed verification"

def link : Repair Cache Edit := fun s e => do
  let x ← e.image
  let c := e.external ++ s.cache
  let plan := LinkDelta.prepare s.input c x.source x.placement x.dir
  finish s plan (LinkComdat.updateMir x.source c) e.error (e.validate x)

set_option maxRecDepth 4096 in
private theorem phases (e : Edit) :
    e.fresh = (do
      let x ← e.image
      let some b := full x.source x.placement x.dir | throw e.error
      e.validate x b
      return b) := by
  cases e with
  | mk r mode extra =>
    cases mode with
    | runtime =>
      simp only [Edit.fresh,Edit.image,Edit.error,Edit.validate,Runtime.link]
      cases Runtime.prepare r with
      | error => rfl
      | ok x =>
        simp only [Bind.bind,Except.bind,show full x.source x.placement x.dir = x.encode from rfl]
        cases x.encode <;> rfl
    | ordinary =>
      simp only [Edit.fresh,Edit.image,Edit.error,Edit.validate,LinkReference.link]
      cases LinkReference.prepare r with
      | error => rfl
      | ok j =>
        simp only [Bind.bind,Except.bind,pure,Except.pure,
          show full j.source (layout j) (directory j) = build j from rfl]
        cases build j <;> rfl

/-- Unconditional. Neither producer has to succeed. Even the precise
diagnostic is independent of the predecessor and all supplied rows. -/
theorem exact_link : Equivalent link Edit.fresh := by
  intro s e
  rw [phases]
  unfold link
  cases h : e.image with
  | error => rfl
  | ok x =>
    exact finish_exact s _ _ _ _ _ (prepare_exact s.input (e.external ++ s.cache)
      x.source x.placement x.dir)

/-- A successful edit installs a verified binding cache for the same
job and an executable patch for the previous physical file. -/
theorem published {s : LinkDelta.State Cache} {e : Edit} {u : Update s}
    (ok : link s e = .ok u) :
    e.fresh = .ok u.file ∧ u.patch.run s.input = some u.file ∧
    ∃ x, e.image = .ok x ∧
      LinkDelta.prepare s.input (e.external ++ s.cache) x.source x.placement x.dir = some u.patch ∧
      u.cache = update x.source (e.external ++ s.cache) ∧
      ∀ r ∈ u.cache, usable x.source.input r.key r := by
  refine ⟨by rw [← exact_link s e,ok]; rfl,u.wrote,?_⟩
  obtain ⟨x,parsed,rest⟩ := bind_read ok
  obtain ⟨cache,plan⟩ := finish_cache rest
  rw [LinkComdat.update_eq,LinkBindingRepair.update_eq] at cache
  exact ⟨x,parsed,plan,cache,by rw [cache]; exact updated _ _⟩

/-- The state can come from any producer or any preceding trace.
Bytes already equal to this request's output imply zero stores, even
when the request or the set of speculative cache rows has changed. -/
theorem resume {s : LinkDelta.State Cache} {e : Edit} {b : ByteArray}
    (old : s.file = some b) (ok : e.fresh = .ok b) :
    ∃ u, link s e = .ok u ∧ u.file = b ∧ u.patch.writes = [] := by
  obtain ⟨u,h,same,wrote⟩ := success exact_link s ok
  obtain ⟨_,_,_,_,prepared,_⟩ := published h
  refine ⟨u,h,same,unchanged prepared ?_⟩
  have size : s.input = b := by simp [LinkDelta.State.input,old]
  exact wrote.trans (congrArg some size.symm)

theorem edits (s : LinkDelta.State Cache) (es : List Edit) :
    (run link s es).1 = es.map Edit.fresh ∧
    (run link s es).2.file = (es.map Edit.fresh).foldl visible s.file :=
  history exact_link _ _

end LinkDelta.Static
