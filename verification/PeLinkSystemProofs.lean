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

/-- Settling the exports only adds names to keep. -/
private theorem share_built {j k : Job} {r s : Resolved} (built : r.Built) (h : share j r = .ok (k,s)) : s.Built := by
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  cases h
  exact .other built _ _ _

/-- The definitions come from loading files one after the other. -/
private theorem gather_from {files : Files} {g : Gathered} {rules : Rules Snapshot} {own : ObjectFile} : ∀ {inputs : List Input} {paths : List String} {j : Job} {fuel : Nat}
    {libraries : List (String × Input)} {names : List Named},
    (gatherFrom rules own inputs paths j fuel libraries names : Snapshot Gathered).run files = .ok g →
      g.resolved.Built
  | _, _, _, 0, _, _, h => by cases h
  | _, _, _, fuel+1, _, _, h => by
    unfold gatherFrom at h
    obtain ⟨_,_,h⟩ := bind_run.mp h
    obtain ⟨r,hr,h⟩ := bind_run.mp h
    obtain ⟨_,_,h⟩ := bind_run.mp h
    obtain ⟨_,_,h⟩ := bind_run.mp h
    dsimp only at h
    split at h
    · obtain ⟨⟨_,_⟩,hs,h⟩ := bind_run.mp h
      cases h
      exact share_built (Resolved.choose_built (lift_run.mp hr)) (lift_run.mp hs)
    · obtain ⟨_,_,h⟩ := bind_run.mp h
      exact gather_from h

private theorem search_built {groups : List (List (List Candidate))} {s t : Resolved × Std.HashSet (String × Nat)} (h : s.1.Built)
    (ok : bfdSearch.run s groups = .ok t) : t.1.Built := by
  obtain ⟨_,_,loads,_⟩ := Search.run_exact ok
  suffices ∀ s ms t, bfdSearch.Loads s ms t → s.1.Built → t.1.Built from this _ _ _ loads h
  intro s ms t loads
  induction loads with
  | none => exact id
  | more _ one _ ih =>
    intro h
    obtain ⟨_,hr,one⟩ := bind_ok.mp one
    cases one
    exact ih (.load h hr)

private theorem added_built {files : List ObjectFile} {r t : Resolved} (h : r.Built)
    (ok : files.foldlM (fun r o => r.load (.object o)) r = .ok t) : t.Built := by
  induction files generalizing r with
  | nil => cases ok; exact h
  | cons o files ih =>
    obtain ⟨_,one,ok⟩ := bind_ok.mp ok
    exact ih (.load h one) ok

private theorem own_built {r t : Resolved} (h : r.Built) (ok : finishOwn r = .ok t) : t.Built := by
  unfold finishOwn at ok
  split at ok
  · next first =>
    split at ok
    · next own => exact .finish h own first ok
    · cases ok; exact h
  · cases ok; exact h

private theorem choose_built {j lax added names files r} (h : chooseBfd j lax added names files = .ok r) : r.Built := by
  unfold chooseBfd at h
  obtain ⟨_,one,h⟩ := bind_ok.mp h
  obtain ⟨_,two,h⟩ := bind_ok.mp h
  obtain ⟨_,three,h⟩ := bind_ok.mp h
  obtain ⟨_,own,h⟩ := bind_ok.mp h
  obtain ⟨⟨_,_⟩,four,h⟩ := bind_ok.mp h
  cases h
  suffices start : _ from substitute_built (own_built (search_built (.ask start two) three) own) four
  match added with
  | [] => cases one; exact .start _ _
  | o::more =>
    obtain ⟨_,first,one⟩ := bind_ok.mp one
    exact added_built (.begin (.start _ _) rfl first) one

private theorem bfd_built {files : Files} {rules : Rules Snapshot} {added j g}
    (h : (gatherBfd rules added j : Snapshot Gathered).run files = .ok g) : g.resolved.Built := by
  unfold gatherBfd at h
  obtain ⟨_,_,h⟩ := bind_run.mp h
  obtain ⟨_,_,h⟩ := bind_run.mp h
  obtain ⟨⟨_,_⟩,_,h⟩ := bind_run.mp h
  obtain ⟨_,chosen,h⟩ := bind_run.mp h
  obtain ⟨_,_,h⟩ := bind_run.mp h
  cases h
  exact choose_built (lift_run.mp chosen)

private theorem again_built {files : Files} {settled : Bool} {last g : Gathered} {again : Snapshot Gathered} (h : last.resolved.Built)
    (more : ∀ g, again.run files = .ok g → g.resolved.Built) (ok : (orAgain settled last again).run files = .ok g) : g.resolved.Built := by
  unfold orAgain at ok
  split at ok
  · cases ok; exact h
  · exact more _ ok

private theorem gnu_built {files : Files} {j g} (h : (gatherGnu j : Snapshot Gathered).run files = .ok g) : g.resolved.Built := by
  obtain ⟨_,one,h⟩ := bind_run.mp h
  obtain ⟨_,two,h⟩ := bind_run.mp h
  obtain ⟨_,three,h⟩ := bind_run.mp h
  obtain ⟨_,settled,h⟩ := bind_run.mp h
  obtain ⟨⟨_,_⟩,shared,h⟩ := bind_run.mp h
  cases h
  have built := again_built (again_built (bfd_built one) (fun _ => bfd_built) two) (fun _ => bfd_built) three
  exact share_built (settle_built built (lift_run.mp settled)) (lift_run.mp shared)

private theorem gather_built {files : Files} {j g} (h : (gather j : Snapshot Gathered).run files = .ok g) : g.resolved.Built := by
  obtain ⟨_,_,h⟩ := bind_run.mp h
  obtain ⟨_,_,h⟩ := bind_run.mp h
  split at h
  · exact gnu_built h
  · obtain ⟨_,_,h⟩ := bind_run.mp h
    obtain ⟨_,_,h⟩ := bind_run.mp h
    obtain ⟨_,_,h⟩ := bind_run.mp h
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

private theorem complete_missing {j : Job} {r : Resolved} {u : Unit} (h : complete j r = .ok u) : missing j r = [] := by
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  split at h
  · assumption
  · cases h
  · cases h

private theorem prepare_table {j : Job} {r : Resolved} {p : Prepared}
    (h : prepare j r = .ok p) : p.resolved.table = r.table ∧ missing j r = [] := by
  obtain ⟨_,ok,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨s,hs,h⟩ := bind_ok.mp h
  obtain ⟨⟨_,_⟩,ht,h⟩ := bind_ok.mp h
  cases h
  refine ⟨(handlers_table ht).trans ((tls_table hs).trans (automatic_table ..)),?_⟩
  exact complete_missing ok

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

private theorem idle_table (p : Prepared) : (sendIdle p).resolved.table = p.resolved.table := by unfold sendIdle; split <;> rfl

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

private theorem exports_same {x y : Plan} (h : placeExports x = .ok y) : y.job = x.job ∧ y.resolved = x.resolved := by
  unfold placeExports at h
  split at h
  · cases h; exact ⟨rfl,rfl⟩
  · obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    cases h; exact ⟨rfl,rfl⟩

private theorem arrange_same {entry : Option String} {p : Prepared} {x : Plan} (h : arrange entry p = .ok x) :
    x.job = p.job ∧ x.resolved = p.resolved := by
  unfold arrange at h
  simp only [begin_] at h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨z,hz,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨y,hy,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  have := relocations_same hy
  have before := exports_same hz
  simp only [places_same] at this before ⊢
  have both := And.intro (this.1.trans before.1) (this.2.trans before.2)
  split at h
  · obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    cases h; simpa only [places_same] using both
  · cases h; simpa only [places_same] using both

/-- What a successful link consists of. -/
structure Linked (gathered : Resolved) (x : Plan) (b : ByteArray) : Prop where
  /-- Files and definitions were chosen among the inputs, and none that
  anything refers to is missing. `Linked.defined` says what that means.
  The names that are exported are kept too. -/
  chosen : gathered.Built
  complete : ∀ name ∈ gathered.table.undefined, gathered.uses name = false
  /-- The image is made with the same definitions. -/
  same : x.resolved.table = gathered.table
  /-- The bytes passed the audit. -/
  facts : ∃ v r, Facts x b v r

/-- A command that succeeds on some files has written an audited link of
them, and perhaps an import library with a record for each export. -/
theorem link_exact {style : Style} {searches args : List String} {files : Files} {job : Job} {out : List (String × ByteArray)}
    (h : (link style searches args : Snapshot _).run files = .ok (job,out)) :
    ∃ gathered x path b more, out = (path,b)::more ∧ Linked gathered x b ∧
      ∀ l ∈ more, Library.Holds l.1 l.2 (x.job.records x.job.name l.1) := by
  obtain ⟨_,_,h⟩ := bind_run.mp h
  obtain ⟨_,_,h⟩ := bind_run.mp h
  obtain ⟨g,hg,h⟩ := bind_run.mp h
  obtain ⟨p,hp,h⟩ := bind_run.mp h
  obtain ⟨p',hp',h⟩ := bind_run.mp h
  obtain ⟨x,hx,h⟩ := bind_run.mp h
  obtain ⟨⟨⟨b,v,r⟩,facts⟩,_,h⟩ := bind_run.mp h
  obtain ⟨more,hm,h⟩ := bind_run.mp h
  cases h
  have table := prepare_table (lift_run.mp hp)
  have same := arrange_same (lift_run.mp hx)
  refine ⟨g.resolved,x,_,b,more,rfl,⟨gather_built hg,missing_none table.2,by rw [same.2,extend_table (lift_run.mp hp'),idle_table]; exact table.1,v,r,facts⟩,fun l hl => ?_⟩
  have hm := lift_run.mp hm
  unfold implib at hm
  split at hm
  · cases hm; cases hl
  · obtain ⟨⟨c,holds⟩,_,hm⟩ := bind_ok.mp hm
    cases hm
    cases List.mem_singleton.mp hl
    rw [same.1]
    exact holds


/-- A relocation of any file that refers to a name from elsewhere has a
definition of that name in a file of the link. -/
theorem Linked.defined {gathered : Resolved} {x : Plan} {b : ByteArray} (h : Linked gathered x b) {i : Nat} {o : ObjectFile}
    {t : Section} {q : Fixup} {s : Symbol} (ho : gathered.files[i]? = some (.object o)) (ht : t ∈ o.sections)
    (hq : q ∈ t.fixups) (hs : o.symbols[q.target]? = some s) (needs : s.needs = true) :
    ∃ g c f, gathered.table.find? s.name = some g ∧ g.chosen = some c ∧ gathered.files[c.file]? = some f ∧
      f.Defines c.symbol s.name := by
  have complete := h.complete
  refine h.chosen.exact ho hs needs fun mem => ?_
  have unused := complete _ mem
  have isGlobal : s.isGlobal = true := by simp_all [Symbol.needs]
  refine absurd unused (Bool.ne_false_of_eq_true ?_)
  simp only [Resolved.uses,Bool.or_eq_true]
  refine .inr (Array.any_eq_true'.mpr ⟨_,Array.mem_of_getElem? ho,?_⟩)
  refine Array.any_eq_true'.mpr ⟨t,ht,Array.any_eq_true'.mpr ⟨q,hq,?_⟩⟩
  simp [hs,isGlobal]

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
