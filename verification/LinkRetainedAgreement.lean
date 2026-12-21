import LinkRetained

/-! Agreement at the placements actually selected, including total
fallback, exact diagnostics and use of the previous physical file. -/
namespace LinkRetained
open LinkObjects LinkPlan LinkReference
open LinkDelta (Answer Update commit result)

set_option maxRecDepth 4096

def chosen (m : Memo) (j : Job) (flag : Bool) := if flag then propose m j else j

structure Installed (s : State) (e : Edit) (j : Job) (u : Update s) (b : ByteArray) : Prop where
  parsed : prepare e.request = .ok j
  built : build j = some b
  writer : write s e.extra (chosen s.cache j u.cache.reserved) u.cache.reserved = .ok u
  policy : if u.cache.reserved then Pinned s.cache j u.cache.placement
           else u.cache.placement = layout j ∧ u.file = b
  valid : Implements j u.cache.placement u.file
  fresh : Implements j (layout j) b
  agree : Agree j.source (observed j.source u.cache.placement u.file) (observed j.source (layout j) b)

inductive Step (s : State) (e : Edit) : Answer s → Except String ByteArray → Prop where
  | failed (msg) : Step s e (.error msg) (.error msg)
  | installed {j u b} (ok : Installed s e j u b) : Step s e (.ok u) (.ok b)

variable {s : State} {e : Edit} {j : Job} {u : Update s} {b : ByteArray}

private theorem fallback (parsed : prepare e.request = .ok j) :
    Step s e (write s e.extra j false) (canonical j) := by
  have exact := written s e.extra j false
  cases h : write s e.extra j false with
  | error msg =>
    rw [← exact,h]
    exact .failed msg
  | ok u =>
    obtain ⟨built,cache⟩ := produced h
    have valid := implements (build_correct built) (supported parsed)
    rw [← exact,h]
    apply Step.installed (j := j)
    refine ⟨parsed,built,?_,?_,?_,valid,?_⟩
    · rw [cache]; exact h
    · rw [cache]; exact ⟨rfl,rfl⟩
    · rw [cache]; exact valid
    · rw [cache]; exact agree valid.2 valid.2

private theorem keep (parsed : prepare e.request = .ok j)
    (hit : attempt s e.extra j = some u) : Step s e (.ok u) (canonical j) := by
  obtain ⟨wrote,pin,valid,b,built⟩ := reserved hit
  have fresh := implements (build_correct built) (supported parsed)
  have cache := (produced wrote).2
  rw [canonical,built]
  apply Step.installed (j := j)
  refine ⟨parsed,built,?_,?_,valid,fresh,agree valid.2 fresh.2⟩
  · rw [cache]; exact wrote
  · rw [ite_eq_left (show u.cache.reserved = true from by rw [cache]; rfl)]
    exact pin

private theorem fresh_eq (e : Edit) :
    LinkReference.link e.request = (prepare e.request).bind canonical := by
  unfold LinkReference.link
  cases prepare e.request with
  | error => rfl
  | ok j =>
    simp only [Bind.bind,Except.bind,canonical]
    cases build j <;> rfl

/-- In particular, a bad old layout can neither force a refusal nor
admit a request which a fresh link rejects. -/
theorem correct (s : State) (e : Edit) :
    Step s e (repair s e) (LinkReference.link e.request) := by
  rw [fresh_eq,repair]
  cases h : prepare e.request with
  | error msg => exact .failed msg
  | ok j =>
    simp only [Bind.bind,Except.bind]
    cases hit : attempt s e.extra j with
    | none => exact fallback h
    | some u => exact keep h hit

theorem Installed.plan (ok : Installed s e j u b) :
    let k := chosen s.cache j u.cache.reserved
    u.cache = memo s k e.extra u.cache.reserved ∧
    u.cache.rows = update j.source (e.extra ++ s.cache.rows) ∧
    (∀ r ∈ u.cache.rows, usable j.source.input r.key r) ∧
    LinkDelta.prepare s.input (e.extra ++ s.cache.rows) j.source (layout k) (directory k) =
      some u.patch := by
  intro k
  have src : k.source = j.source := by dsimp only [k,chosen]; split <;> rfl
  obtain ⟨cache,plan⟩ := LinkDelta.finish_cache ok.writer
  have rowsEq : u.cache.rows = update j.source (e.extra ++ s.cache.rows) := by
    calc
      _ = rows s k e.extra := congrArg Memo.rows cache
      _ = _ := by rw [rows,src,LinkComdat.update_eq,LinkBindingRepair.update_eq]
  refine ⟨cache,rowsEq,by rw [rowsEq]; exact updated _ _,?_⟩
  change LinkDelta.prepare _ _ k.source (layout k) (directory k) = some u.patch at plan
  rwa [src] at plan

theorem Installed.null (ok : Installed s e j u b) :
    u.patch.writes = [] ↔ u.file =
      LinkDelta.resize s.input (directory (chosen s.cache j u.cache.reserved)).size := by
  obtain ⟨apart,fits,p⟩ := LinkDelta.prepare_plan ok.plan.2.2.2
  have wrote := u.wrote
  rw [p,LinkDelta.patch_exact _ apart fits] at wrote
  rw [p,LinkDelta.patch_null _ apart fits,wrote,Option.some.injEq]

end LinkRetained
