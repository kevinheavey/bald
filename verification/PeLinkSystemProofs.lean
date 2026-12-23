import PeLinkSystem
import PeLinkProofs
import PeLinkResolveProofs

/-! The meaning of a whole link: if the command succeeds on some files, its
output runs as the chosen input sections say. -/
namespace PeLink.Link
open CoreLink

private theorem bind_run {x : Snapshot α} {f : α → Snapshot β} {files : Files} {y : β} :
    (x >>= f) files = .ok y ↔ ∃ a, x files = .ok a ∧ f a files = .ok y := bind_ok

private theorem lift_run {x : Result α} {files : Files} {y : α} :
    (Disk.lift x : Snapshot α) files = .ok y ↔ x = .ok y := by
  cases x <;> simp [Disk.lift,Disk.fail,pure,ReaderT.pure,Except.pure,throw,throwThe,MonadExceptOf.throw]

/-- The definitions come from one run of symbol resolution. -/
private theorem gather_from {files : Files} {g : Gathered} : ∀ {inputs : List Input} {paths : List String} {j : Job} {fuel : Nat}
    {libraries : List (String × Input)} {names : List Named},
    (gatherFrom inputs paths j fuel libraries names : Snapshot Gathered) files = .ok g →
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

private theorem tls_table {r s : Resolved} (h : lowerTls r = .ok s) : s.table = r.table := by
  unfold lowerTls at h
  split at h
  · simp only at h
    split at h
    · obtain ⟨_,_,h⟩ := bind_ok.mp h
      obtain ⟨_,_,h⟩ := bind_ok.mp h
      cases h; rfl
    · cases h; rfl
  · cases h; rfl

private theorem prepare_table {alignments : Array (String × Nat)} {r : Resolved} {p : Prepared}
    (h : prepare alignments r = .ok p) : p.resolved.table = r.table ∧ r.table.undefined = [] := by
  obtain ⟨_,ok,h⟩ := bind_ok.mp h
  obtain ⟨s,hs,h⟩ := bind_ok.mp h
  cases h
  refine ⟨by have := tls_table hs; exact this,?_⟩
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  split at ok
  · assumption
  · cases ok
  · cases ok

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

private theorem arrange_same {j : Job} {entry : String} {p : Prepared} {x : Plan} (h : arrange j entry p = .ok x) :
    x.job = j ∧ x.resolved = p.resolved := by
  unfold arrange at h
  simp only at h
  split at h
  · obtain ⟨_,_,h⟩ := bind_ok.mp h
    obtain ⟨y,hy,h⟩ := bind_ok.mp h
    cases h
    have := relocations_same hy
    simp only [places_same] at this ⊢
    exact this
  · cases h

/-- What a successful link consists of. -/
structure Linked (gathered : Resolved) (x : Plan) (b : ByteArray) : Prop where
  /-- Files and definitions were chosen among the inputs, and none is
  missing. `Resolved.run_exact` says what that means. -/
  chosen : ∃ q, Resolved.run q = .ok gathered
  complete : gathered.table.undefined = []
  /-- The image is made with the same definitions. -/
  same : x.resolved.table = gathered.table
  /-- The bytes passed the audit. -/
  facts : ∃ v r, Facts x b v r

/-- A command that succeeds on some files has written an audited link of them. -/
theorem link_exact {style : Style} {searches args : List String} {files : Files} {path : String} {b : ByteArray}
    (h : (link style searches args : Snapshot _) files = .ok (path,b)) : ∃ gathered x, Linked gathered x b := by
  obtain ⟨_,_,h⟩ := bind_run.mp h
  obtain ⟨_,_,h⟩ := bind_run.mp h
  obtain ⟨g,hg,h⟩ := bind_run.mp h
  obtain ⟨p,hp,h⟩ := bind_run.mp h
  obtain ⟨x,hx,h⟩ := bind_run.mp h
  obtain ⟨⟨⟨_,v,r⟩,facts⟩,_,h⟩ := bind_run.mp h
  cases h
  obtain ⟨_,_,hg⟩ := bind_run.mp hg
  obtain ⟨_,_,hg⟩ := bind_run.mp hg
  have table := prepare_table (lift_run.mp hp)
  exact ⟨g.resolved,x,gather_from hg,table.2,by rw [(arrange_same (lift_run.mp hx)).2]; exact table.1,v,r,facts⟩

/-- The image runs as `Runs` says at every address that it allows. With
`relative_exact`, `pointer_exact` and `target_exact`, calls and pointers
reach the definitions that were chosen. -/
theorem link_runs {gathered : Resolved} {x : Plan} {b : ByteArray} (h : Linked gathered x b) :
    ∃ v, Sound b v ∧ ∀ at_ found, (x.job.fixed = true → at_ = x.job.base) → Runs x (v.loaded b at_ found) at_ found := by
  obtain ⟨v,r,facts⟩ := h.facts
  exact ⟨v,facts.sound,fun at_ found allowed => runs facts at_ found allowed⟩

end PeLink.Link
