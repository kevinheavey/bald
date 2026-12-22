import LinkGuard

/-! Correctness requires no trust in the route, byte queue, recovered
placement, previous image or cached bindings. The ordinary static
request alone fixes the comparison with the fresh linker. -/
namespace LinkGuard
open LinkObjects LinkPlan LinkReference
open LinkObjects.Observed (Produced)

def Written (s : State) (e : Edit) (u : Image) : Prop :=
  match u.writer with
  | .native => attempt s e = .ok u ∧ Produced s.file e.kind e.plan u.file
  | .sparse why p => attempt s e = .error why ∧ p.run s.input = some u.file ∧
      ∃ x, LinkRetained.repair s e.input = .ok x ∧ u = sparse why x

structure Installed (s : State) (e : Edit) (j : Job) (u : Image) (b : ByteArray) : Prop where
  parsed : prepare e.input.request = .ok j
  built : build j = some b
  wrote : Written s e u
  valid : Implements j u.cache.placement u.file
  fresh : Implements j (layout j) b
  agree : Agree j.source (observed j.source u.cache.placement u.file) (observed j.source (layout j) b)
  cached : u.cache.rows = update j.source (e.input.extra ++ s.cache.rows)
  anchored : LinkRetained.Anchored u.cache

inductive Step (s : State) (e : Edit) : ResultOf Image → ResultOf ByteArray → Prop where
  | refused (msg) : Step s e (.error msg) (.error msg)
  | installed {j u b} (ok : Installed s e j u b) : Step s e (.ok u) (.ok b)

def fresh (e : Edit) := LinkReference.link e.input.request

variable {s : State} {e : Edit} {u : Image}

theorem accepted (hit : attempt s e = .ok u) :
    Step s e (.ok u) (fresh e) := by
  obtain ⟨j,ready,rest⟩ := bind_read hit
  obtain ⟨_,can,rest⟩ := bind_read rest
  obtain ⟨file,made,rest⟩ := bind_read rest
  obtain ⟨l,_,rest⟩ := bind_read rest
  obtain ⟨_,ok,done⟩ := bind_read rest
  obtain ⟨b,built⟩ := (LinkRetained.possible_iff j).mp (checked can)
  have valid := (verifyAt_iff ..).mp (checked ok)
  have linked := implements (build_correct built) (supported ready)
  have same : fresh e = .ok b := (link_iff ..).mpr ⟨j,ready,built⟩
  cases done
  rw [same]
  refine .installed (j := j) ⟨ready,built,⟨hit,Observed.produced made⟩,
    valid,linked,agree valid.2 linked.2,?_,?_⟩
  · simp only [remember,LinkRetained.rows,LinkComdat.update_eq,LinkBindingRepair.update_eq]
  · intro r mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl

/-- A failed validation cannot turn a valid request into a refusal.
An impossible canonical layout cannot be rescued by a lucky placement. -/
theorem correct (s : State) (e : Edit) : Step s e (repair s e) (fresh e) := by
  rw [repair]
  cases h : attempt s e with
  | ok u => exact accepted h
  | error msg =>
    have rel : LinkRetained.Step s e.input (LinkRetained.repair s e.input) (fresh e) :=
      LinkRetained.correct s e.input
    generalize made : LinkRetained.repair s e.input = a at rel ⊢
    generalize fresh e = b at rel ⊢
    cases rel with
    | failed err => exact .refused err
    | @installed j x b ok =>
      exact .installed (j := j) (u := sparse msg x)
        ⟨ok.parsed,ok.built,⟨h,x.wrote,x,made,rfl⟩,ok.valid,ok.fresh,ok.agree,
         ok.plan.2.1,LinkRetained.anchored made⟩

theorem installed (success : repair s e = .ok u) :
    ∃ j b, fresh e = .ok b ∧ Installed s e j u b := by
  have h := correct s e
  rw [success] at h
  generalize fresh e = a at h ⊢
  cases h with
  | installed ok => exact ⟨_,_,rfl,ok⟩

theorem error_iff {msg : String} : repair s e = .error msg ↔ fresh e = .error msg := by
  have h := correct s e
  generalize repair s e = a at h ⊢
  generalize fresh e = b at h ⊢
  cases h <;> simp

/-- A true retry needs no writes, including immediately after a sparse
recovery. This conclusion does not require a native symbol table or
a successful placement search in the fallback image. -/
theorem Installed.retry {j : Job} {b : ByteArray} (ok : Installed s e j u b) (next : LinkRetained.Edit)
    (same : next.request = e.input.request) :
    let t := advance s (.ok u)
    let x : Edit := ⟨next,.nullHit,.unchanged⟩
    repair t x = .ok ⟨u.file,remember t x j u.cache.placement,.native⟩ := by
  have can := (LinkRetained.possible_iff j).mpr ⟨b,ok.built⟩
  have valid := (verifyAt_iff ..).mpr ok.valid
  simp only [repair,attempt,hint,same,ok.parsed,Bind.bind,Except.bind,can,Relr.Elf.need,
    advance,Observed.Plan.apply,BEq.rfl,ite_true,pure,Except.pure,valid]

end LinkGuard
