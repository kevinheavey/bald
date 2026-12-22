import LinkBatchHistory
import LinkBatchKindWriters
import LinkBatchLld
import LinkRetainedHistory

/-! Whole-section writers at the placements chosen by the incremental
linker, without a post-link audit. The section can move, keep its old
address or return to the canonical layout. The assignment mode and
the global name routing can be chosen anew at every occurrence. -/
open LinkPlan LinkObjects LinkReference
namespace LinkRetained
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- Start from the physical symbol records both for the global table
and for the replacement selector. LLD needs ordinary (non-unique)
uses. The GNU mode uses the decoded symbol kinds unconditionally. -/
structure Sections (r : Request) (j : Job) (l : Layout) (b : ByteArray) : Prop where
  globalTable : ∀ mode, Batch.Agrees (Batch.withMasks mode r (Batch.nativeDefinitions r)) r j l b
  replacement : Batch.Agrees (Batch.physicalRequests r) r j l b
  lld : Batch.OrdinaryUses j → ∀ mode, Batch.Agrees (Batch.lld mode r) r j l b
  scanned : ∀ {ws : List Keys.Work} {old : Keys.Bases} {route : Batch.Router},
    Batch.Partition ws old → Batch.Registered route (ws.map Keys.Work.shard) r j →
    ∀ mode, Batch.ScannedImage ws old route (Batch.withMasks mode r (Batch.nativeDefinitions r)) r j l b

theorem sections {r j l b} (ready : prepare r = .ok j) (file : Implements j l b)
    (host : Batch.InCore r) (small : (Batch.catalog j).length ≤ 2^64) :
    Sections r j l b := by
  have physical := fun mode => Batch.physical_agrees mode ready file host small
  exact ⟨fun mode => (physical mode).1,(physical .general).2,
    fun plain mode => Batch.lld_agrees mode ready file host small plain,
    fun partition names mode => Batch.physical_scanned mode ready file host small partition names⟩

theorem Installed.sections {s : State} {e : Edit} {j : Job} {u : LinkDelta.Update s} {b}
    (ok : Installed s e j u b) (host : Batch.InCore e.request)
    (small : (Batch.catalog j).length ≤ 2^64) :
    Sections e.request j u.cache.placement u.file ∧ Sections e.request j (layout j) b :=
  ⟨LinkRetained.sections ok.parsed ok.valid host small,
   LinkRetained.sections ok.parsed ok.fresh host small⟩

private theorem occurrence {s : State} {pre post : List Edit} {e : Edit} {file}
    (printed : (LinkDelta.run repair s (pre ++ e::post)).1[pre.length]? = some (.ok file)) :
    let old := (LinkDelta.run repair s pre).2
    ∃ u, repair old e = .ok u ∧ u.file = file := by
  induction pre generalizing s with
  | nil =>
    simp only [List.nil_append,LinkDelta.run,List.length_nil,List.getElem?_cons_zero,
      Option.some.injEq] at printed ⊢
    cases step : repair s e with
    | error => simp [step,LinkDelta.result,Except.map] at printed
    | ok u => exact ⟨u,rfl,by simpa [step,LinkDelta.result,Except.map] using printed⟩
  | cons a pre ih =>
    simp only [List.cons_append,LinkDelta.run,List.length_cons,List.getElem?_cons_succ] at printed ⊢
    exact ih printed

/-- A successful result at any position, including one following a
refusal. The prior file is the one at the end of the prefix. The
writers start at the actual input sections and finish at the loaded
bytes of this publication and the independent fresh link. -/
theorem at_edit {s : State} {pre post : List Edit} {e : Edit} {file}
    (printed : (LinkDelta.run repair s (pre ++ e::post)).1[pre.length]? = some (.ok file))
    (host : Batch.InCore e.request) :
    let old := (LinkDelta.run repair s pre).2
    ∃ u j b, repair old e = .ok u ∧ u.file = file ∧ u.patch.run old.input = some file ∧
      fresh e = .ok b ∧ Installed old e j u b ∧
      ((Batch.catalog j).length ≤ 2^64 →
        Sections e.request j u.cache.placement file ∧ Sections e.request j (layout j) b) := by
  obtain ⟨u,ran,rfl⟩ := occurrence printed
  obtain ⟨j,b,built,ok⟩ := published ran
  exact ⟨u,j,b,ran,rfl,u.wrote,built,ok,fun small => ok.sections host small⟩

end LinkRetained

namespace LinkHistoryNative.Sections
open LinkRetained (Edit Installed Sections)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- The runtime linker may add an unwind index. Keep its layout
distinct from the ordinary fresh link. Both planners see the same
request and the same preceding publication. -/
def Alternatives (s : LinkRetained.State) (e : Edit) (j : Job) :=
  (∃ msg, LinkRetained.repair s e = .error msg ∧ LinkRetained.fresh e = .error msg) ∨
  ∃ u b, LinkRetained.repair s e = .ok u ∧ u.patch.run s.input = some u.file ∧
    LinkRetained.fresh e = .ok b ∧ Installed s e j u b ∧
    Sections e.request j u.cache.placement u.file ∧ Sections e.request j (layout j) b

theorem Checked.alternatives {e : Edit} {file ref} (x : Checked e.request file ref)
    (s : LinkRetained.State) : Alternatives s e x.job := by
  have step : LinkRetained.Step s e (LinkRetained.repair s e) (LinkRetained.fresh e) :=
    LinkRetained.correct s e
  unfold Alternatives
  generalize LinkRetained.repair s e = a at step ⊢
  generalize LinkRetained.fresh e = y at step ⊢
  cases step with
  | failed msg => exact .inl ⟨msg,rfl,rfl⟩
  | @installed j u b ok =>
    have same : j = x.job := Except.ok.inj (ok.parsed.symm.trans x.ready)
    subst j
    exact .inr ⟨u,b,rfl,u.wrote,rfl,ok,ok.sections x.inCore x.small⟩

theorem retained {initial final : Option ByteArray} {pre post : List Sample}
    {v r record p notes cache side file}
    (ok : replay initial (pre ++ ⟨v,r,record,.published p notes cache side file⟩ :: post) =
      .ok final) :
    let last := pre.foldl advance initial
    ∃ k, ∃ c : Publication last v r record k p notes cache side file,
      ∃ x : Checked c.request file c.fresh,
        Sections c.request x.job x.native file ∧ Sections c.request x.job x.fresh c.fresh ∧
        ∀ memo extra, Alternatives ⟨last,memo⟩ ⟨c.request,extra⟩ x.job := by
  obtain ⟨k,c,⟨x⟩⟩ := every_publication ok
  exact ⟨k,c,x,LinkRetained.sections x.ready x.loaded x.inCore x.small,
    LinkRetained.sections x.ready x.linked x.inCore x.small,
    fun memo extra => Checked.alternatives (e := ⟨c.request,extra⟩) x ⟨_,memo⟩⟩

run_cmd do
  for thm in [``LinkRetained.Installed.sections, ``LinkRetained.at_edit, ``retained] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {thm}"

end LinkHistoryNative.Sections
