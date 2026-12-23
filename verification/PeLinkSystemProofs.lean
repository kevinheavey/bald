import PeLinkSystem
import PeLinkAutomaticProofs
import PeLinkResolveProofs
import PeLinkReachProofs

/-! The meaning of a whole link: if the command succeeds on some files, its
output runs as the chosen input sections say. -/
namespace PeLink.Link
open CoreLink

private theorem bind_run {x : Snapshot α} {f : α → Snapshot β} {files : Files} {y : β} :
    (x >>= f).run files = .ok y ↔ ∃ a, x.run files = .ok a ∧ (f a).run files = .ok y := bind_ok

private theorem lift_run {x : Result α} {files : Files} {y : α} :
    (Disk.lift x : Snapshot α).run files = .ok y ↔ x = .ok y := by
  cases x <;> simp [Disk.lift,Disk.fail,pure]

/-- The definitions come from one run of symbol resolution. -/
private theorem gather_from {files : Files} {g : Gathered} {rules : Rules Snapshot} : ∀ {inputs : List Input} {paths : List String} {j : Job} {fuel : Nat}
    {libraries : List (String × Input)} {names : List Named},
    (gatherFrom rules inputs paths j fuel libraries names : Snapshot Gathered).run files = .ok g →
      ∃ q, Resolved.run q = .ok g.resolved
  | _, _, _, 0, _, _, h => by cases h
  | _, _, _, fuel+1, _, _, h => by
    unfold gatherFrom at h
    obtain ⟨_,_,h⟩ := bind_run.mp h
    obtain ⟨r,hr,h⟩ := bind_run.mp h
    obtain ⟨_,_,h⟩ := bind_run.mp h
    obtain ⟨_,_,h⟩ := bind_run.mp h
    split at h
    · cases h; exact ⟨_,lift_run.mp hr⟩
    · obtain ⟨_,_,h⟩ := bind_run.mp h
      exact gather_from h

private theorem tls_table {m : Machine} {r s : Resolved} (h : lowerTls m r = .ok s) : s.table = r.table := by
  unfold lowerTls at h
  split at h
  · simp only at h
    split at h
    · obtain ⟨_,_,h⟩ := bind_ok.mp h
      obtain ⟨_,_,h⟩ := bind_ok.mp h
      cases h; rfl
    · cases h; rfl
  · cases h; rfl

private theorem handlers_table {j k : Job} {r s : Resolved} (h : lowerHandlers j r = .ok (k,s)) : s.table = r.table := by
  unfold lowerHandlers at h
  split at h
  · cases h; rfl
  · simp only at h
    split at h
    · cases h
    · split at h <;> cases h <;> rfl

private theorem automatic_table (m : Machine) (r : Resolved) : (lowerAutomatic m r).table = r.table := by
  unfold lowerAutomatic
  split
  · rfl
  · simp only; split <;> rfl

private theorem prepare_table {j : Job} {r : Resolved} {p : Prepared}
    (h : prepare j r = .ok p) : p.resolved.table = r.table ∧ missing j r = [] := by
  obtain ⟨_,ok,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨s,hs,h⟩ := bind_ok.mp h
  obtain ⟨⟨_,_⟩,ht,h⟩ := bind_ok.mp h
  cases h
  refine ⟨(handlers_table ht).trans ((tls_table hs).trans (automatic_table ..)),?_⟩
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  split at ok
  · assumption
  · cases ok
  · cases ok

private theorem missing_none {j : Job} {r : Resolved} (h : missing j r = []) :
    ∀ name ∈ r.table.undefined, r.uses name = false := by
  intro name mem
  unfold missing at h
  split at h
  · simpa using List.filter_eq_nil_iff.mp h name mem
  · rw [h] at mem; cases mem

private theorem extend_table : ∀ {fuel : Nat} {p q : Prepared}, extend fuel p = .ok q →
    q.resolved.table = p.resolved.table
  | 0, _, _, h => by cases h
  | fuel+1, p, q, h => by
    unfold extend at h
    split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · have := extend_table h; exact this

private theorem places_same (j : Job) (gs : List Group) (x : Plan) :
    (placeGroups j x gs).job = x.job ∧ (placeGroups j x gs).resolved = x.resolved := by
  unfold placeGroups
  induction gs generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons g gs ih => rw [List.foldl_cons]; exact ih _

private theorem relocations_same {x y : Plan} (h : placeRelocations x = .ok y) :
    y.job = x.job ∧ y.resolved = x.resolved := by
  unfold placeRelocations at h
  split at h
  · cases h; exact ⟨rfl,rfl⟩
  · obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    cases h; exact ⟨rfl,rfl⟩

private theorem arrange_same {entry : String} {p : Prepared} {x : Plan} (h : arrange entry p = .ok x) :
    x.job = p.job ∧ x.resolved = p.resolved := by
  unfold arrange at h
  simp only [begin_] at h
  split at h
  · obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨y,hy,h⟩ := bind_ok.mp h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    have := relocations_same hy
    simp only [places_same] at this ⊢
    split at h
    · obtain ⟨_,_,h⟩ := bind_ok.mp h
      obtain ⟨_,_,h⟩ := bind_ok.mp h
      cases h; simpa only [places_same] using this
    · cases h; simpa only [places_same] using this
  · cases h

/-- What a successful link consists of. -/
structure Linked (gathered : Resolved) (x : Plan) (b : ByteArray) : Prop where
  /-- Files and definitions were chosen among the inputs, and none that
  anything refers to is missing. `Linked.defined` says what that means. -/
  chosen : ∃ q, Resolved.run q = .ok gathered
  complete : ∀ name ∈ gathered.table.undefined, gathered.uses name = false
  /-- The image is made with the same definitions. -/
  same : x.resolved.table = gathered.table
  /-- The bytes passed the audit. -/
  facts : ∃ v r, Facts x b v r

/-- A command that succeeds on some files has written an audited link of them. -/
theorem link_exact {style : Style} {searches args : List String} {files : Files} {job : Job} {b : ByteArray}
    (h : (link style searches args : Snapshot _).run files = .ok (job,b)) : ∃ gathered x, Linked gathered x b := by
  obtain ⟨_,_,h⟩ := bind_run.mp h
  obtain ⟨_,_,h⟩ := bind_run.mp h
  obtain ⟨g,hg,h⟩ := bind_run.mp h
  obtain ⟨p,hp,h⟩ := bind_run.mp h
  obtain ⟨p',hp',h⟩ := bind_run.mp h
  obtain ⟨x,hx,h⟩ := bind_run.mp h
  obtain ⟨⟨⟨_,v,r⟩,facts⟩,_,h⟩ := bind_run.mp h
  cases h
  obtain ⟨_,_,hg⟩ := bind_run.mp hg
  obtain ⟨_,_,hg⟩ := bind_run.mp hg
  obtain ⟨_,_,hg⟩ := bind_run.mp hg
  have table := prepare_table (lift_run.mp hp)
  exact ⟨g.resolved,x,gather_from hg,missing_none table.2,by rw [(arrange_same (lift_run.mp hx)).2,extend_table (lift_run.mp hp')]; exact table.1,v,r,facts⟩

/-- A relocation of any file that refers to a name from elsewhere has a
definition of that name in a file of the link. -/
theorem Linked.defined {gathered : Resolved} {x : Plan} {b : ByteArray} (h : Linked gathered x b) {i : Nat} {o : ObjectFile}
    {t : Section} {q : Fixup} {s : Symbol} (ho : gathered.files[i]? = some (.object o)) (ht : t ∈ o.sections)
    (hq : q ∈ t.fixups) (hs : o.symbols[q.target]? = some s) (needs : s.needs = true) :
    ∃ g c f, gathered.table.find? s.name = some g ∧ g.chosen = some c ∧ gathered.files[c.file]? = some f ∧
      f.Defines c.symbol s.name := by
  obtain ⟨_,run⟩ := h.chosen
  refine Resolved.run_exact run ho hs needs fun mem => ?_
  have unused := h.complete _ mem
  have isGlobal : s.isGlobal = true := by simp_all [Symbol.needs]
  have used : gathered.uses s.name = true := by
    simp only [Resolved.uses,Bool.or_eq_true]
    refine .inr (Array.any_eq_true'.mpr ⟨_,Array.mem_of_getElem? ho,?_⟩)
    refine Array.any_eq_true'.mpr ⟨t,ht,Array.any_eq_true'.mpr ⟨q,hq,?_⟩⟩
    simp [hs,isGlobal]
  rw [used] at unused
  cases unused

/-- The image runs as `Runs` says at every address that it allows. With
`relative_exact`, `pointer_exact` and `target_exact`, calls and pointers
reach the definitions that were chosen. -/
theorem link_runs {gathered : Resolved} {x : Plan} {b : ByteArray} (h : Linked gathered x b) :
    ∃ v, Sound b v ∧ ∀ at_ found, (x.job.fixed = true → at_ = x.job.base) → Runs x (v.loaded b at_ found) at_ found := by
  obtain ⟨v,r,facts⟩ := h.facts
  exact ⟨v,facts.sound,fun at_ found allowed => runs facts at_ found allowed⟩

/-- MinGW's startup code then gives each use of a DLL's data the address of the
data. `automatic_exact` and `automatic_relative_exact` say so for pointers and instructions. -/
theorem link_starts {gathered : Resolved} {x : Plan} {b : ByteArray} (h : Linked gathered x b) :
    ∃ v, Sound b v ∧ ∀ at_ found, (x.job.fixed = true → at_ = x.job.base) → Runs x (v.loaded b at_ found) at_ found ∧
      ∃ after, correct x.job.target.width at_ x.list.1 x.list.2 (v.loaded b at_ found) = some after ∧ Started x v (v.loaded b at_ found) after at_ found := by
  obtain ⟨v,r,facts⟩ := h.facts
  exact ⟨v,facts.sound,fun at_ found allowed => ⟨runs facts at_ found allowed,started facts at_ found⟩⟩

end PeLink.Link
