import LinkHistoryClients
import Lean

/-! The optimized two-directory update has the same result, including
the first failing diagnostic, as rebuilding and comparing *all* live
applications. The proof holds at every prefix, including rejected edits. -/
namespace LinkHistoryClients
open LinkDelta.Dynamic
open LinkHistoryDynamic (Project)
open LinkObjects (bind_read)
open LinkObjects.Observed (Produced produced)
variable {α : Type} {p : Policy α} {s t : Directory α} {e : Change α}

private theorem outside (r : Recipe α) (fs : Files) {dst : Nat} (h : dst ∉ r.keys)
    (a : ByteArray) : r.scope (install fs dst a) = r.scope fs := by
  funext i
  by_cases different : i = dst
  · subst i
    simp [Recipe.scope,h]
  · simp [Recipe.scope,install,different]

theorem frame (p : Policy α) (s : Directory α) (r u : Recipe α) (a b : ByteArray)
    (dst : u.dst ≠ r.dst) (deps : r.dst ∉ u.keys) :
    u.check p (put s r a b).files = u.check p s.files := by
  simp only [Recipe.check,put,rebuild,Recipe.edit,fresh,outside _ _ deps,readLibraryAt]
  simp [install,dst]

private theorem prune (p : Policy α) (fs : Project) (dst : Nat) (rs : List (Recipe α))
    (safe : ∀ u ∈ rs, dst ∉ u.keys → u.check p fs = .ok ()) :
    checkAll p fs (rs.filter (fun u => dst ∈ u.keys)) = checkAll p fs rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have rest := ih (fun u h => safe u (List.mem_cons_of_mem _ h))
    by_cases hit : dst ∈ r.keys
    · simp only [List.filter_cons,decide_eq_true hit,↓reduceIte,checkAll,rest]
    · have ok := safe r List.mem_cons_self hit
      simp [hit,checkAll,ok,rest]
      rfl

private theorem recheck (ok : Consistent p s) (r : Recipe α) (a b : ByteArray) :
    let fs := (put s r a b).files
    checkAll p fs (r :: (retained s r.dst).filter (fun u => r.dst ∈ u.keys)) =
    checkAll p fs (put s r a b).live := by
  have same := prune p (put s r a b).files r.dst (retained s r.dst) (by
    intro u mem deps
    obtain ⟨prev,h⟩ := List.mem_filter.mp mem
    rw [frame p s r u a b (by simpa using h) deps]
    exact ok u prev)
  change checkAll _ _ (_ :: _) = checkAll _ _ (r :: retained s r.dst)
  simp only [checkAll,same]

theorem exact (ok : Consistent p s) (e : Change α) :
    candidate p true s e = candidate p false s e := by
  simp only [candidate,writers,↓reduceIte,Bool.false_eq_true]
  simp only [recheck ok]
  rfl

private theorem checked {fs : Project} {rs : List (Recipe α)}
    (h : checkAll p fs rs = .ok ()) : ∀ r ∈ rs, r.check p fs = .ok () := by
  induction rs with
  | nil => simp
  | cons x xs ih =>
    rw [checkAll] at h
    obtain ⟨_,first,next⟩ := bind_read h
    intro r mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact first
    · exact ih next _ tail

/-- An installed proposal has both the old-image producer and the
ordinary fresh result, and no previously installed client was lost. -/
theorem installed (ok : Consistent p s) (h : candidate p true s e = .ok t) :
    Consistent p t ∧ ∃ a b, t = put s e.recipe a b ∧
      Produced (s.files.native e.recipe.dst) e.kind e.plan b ∧
      rebuild s.files.reference (e.recipe.edit p) = .ok a := by
  rw [exact ok] at h
  simp only [candidate,Bool.false_eq_true,↓reduceIte] at h
  obtain ⟨b,made,h⟩ := bind_read h
  obtain ⟨a,built,h⟩ := bind_read h
  obtain ⟨_,all,h⟩ := bind_read h
  cases h
  exact ⟨checked all,a,b,rfl,produced made,built⟩

theorem rejected (h : candidate p true s e = .error why) :
    advance p true s e = s := by rw [advance,h]; rfl

theorem step (ok : Consistent p s) (e : Change α) :
    Consistent p (advance p true s e) ∧ advance p true s e = advance p false s e := by
  constructor
  · cases h : candidate p true s e with
    | error => rwa [rejected h]
    | ok t =>
      rw [advance,h]
      exact (installed ok h).1
  · rw [advance,advance,exact ok]

theorem history (ok : Consistent p s) (xs : List (Change α)) :
    Consistent p (run p true s xs) ∧ run p true s xs = run p false s xs := by
  induction xs generalizing s with
  | nil => exact ⟨ok,rfl⟩
  | cons x xs ih =>
    obtain ⟨valid,eq⟩ := step ok x
    obtain ⟨next,same⟩ := ih valid
    refine ⟨next,?_⟩
    change run p true (advance p true s x) xs = run p false (advance p false s x) xs
    rw [same,eq]

theorem anyPrefix (p : Policy α) (xs : List (Change α)) (e : Change α) :
    let s := run p true empty xs
    Consistent p s ∧ candidate p true s e = candidate p false (run p false empty xs) e := by
  obtain ⟨ok,eq⟩ := history (p := p) (s := empty) (by simp [Consistent,empty]) xs
  exact ⟨ok,by rw [← eq]; exact exact ok e⟩

private theorem file {fs : Files} {dst : Nat} {b : ByteArray}
    (ok : readLibraryAt fs dst = .ok b) : fs dst = some b := by
  cases h : fs dst <;> simp [readLibraryAt,h] at ok
  rw [ok]

/-- At every path the *installed*, possibly unchanged, consumer
matches a fresh link against today's dependencies in each tree. -/
theorem current (ok : Consistent p s) {r : Recipe α} (live : r ∈ s.live) :
    ∃ a b, s.files.reference r.dst = some a ∧ s.files.native r.dst = some b ∧
      rebuild s.files.reference (r.edit p) = .ok a ∧
      p.compare r ⟨r.scope s.files.reference,r.scope s.files.native⟩ a b = .ok () := by
  have h := ok r live
  unfold Recipe.check at h
  obtain ⟨a,l,h⟩ := bind_read h
  obtain ⟨b,n,h⟩ := bind_read h
  obtain ⟨f,linked,h⟩ := bind_read h
  by_cases eq : a.data = f.data
  · have same : a = f := congrArg ByteArray.mk eq
    rw [← same] at linked
    exact ⟨a,b,file l,file n,linked,by simpa [eq] using h⟩
  · simp [eq] at h
    contradiction

/-- A successful write to any other path, even a transitive provider,
keeps the previous recipe and its two outputs installed. -/
theorem stays (ok : Consistent p s) {r : Recipe α} (live : r ∈ s.live)
    (other : r.dst ≠ e.recipe.dst) :
    let t := advance p true s e
    r ∈ t.live ∧ t.files.reference r.dst = s.files.reference r.dst ∧
      t.files.native r.dst = s.files.native r.dst := by
  cases h : candidate p true s e with
  | error => exact (by rw [rejected h]; exact ⟨live,rfl,rfl⟩)
  | ok t =>
    obtain ⟨_,a,b,rfl,_⟩ := installed ok h
    simp [advance,h,Except.toOption,put,retained,live,other,install]

theorem survives (ok : Consistent p s) {r : Recipe α} (live : r ∈ s.live)
    {xs : List (Change α)} (other : ∀ x ∈ xs, r.dst ≠ x.recipe.dst) :
    let t := run p true s xs
    r ∈ t.live ∧ t.files.reference r.dst = s.files.reference r.dst ∧
      t.files.native r.dst = s.files.native r.dst ∧ r.check p t.files = .ok () := by
  induction xs generalizing s with
  | nil => exact ⟨live,rfl,rfl,ok r live⟩
  | cons x xs ih =>
    obtain ⟨next,l,n⟩ := stays ok live (other x List.mem_cons_self)
    obtain ⟨still,left,right,check⟩ := ih (step ok x).1 next
      (fun y h => other y (List.mem_cons_of_mem _ h))
    exact ⟨still,left.trans l,right.trans n,check⟩

/-- The set of clients comes from the publications themselves. In a
history from an empty project no installed path can escape observation. -/
def Indexed (s : Directory α) :=
  (s.live.map Recipe.dst).Nodup ∧ ∀ dst,
    dst ∈ s.live.map Recipe.dst ↔ s.files.native dst ≠ none ∨ s.files.reference dst ≠ none

private theorem indexedPut (valid : Indexed s) (r : Recipe α) (a b : ByteArray) :
    Indexed (put s r a b) := by
  have keep : (retained s r.dst).map Recipe.dst =
      (s.live.map Recipe.dst).filter (· != r.dst) := by
    rw [List.filter_map]
    rfl
  unfold Indexed
  simp only [put,List.map_cons,keep]
  constructor
  · exact List.nodup_cons.mpr ⟨by simp,valid.1.filter _⟩
  · intro dst
    by_cases h : dst = r.dst
    · simp [install,h]
    · simp [install,h,valid.2 dst]

private theorem indexedRun (ok : Consistent p s) (valid : Indexed s) (xs : List (Change α)) :
    Indexed (run p true s xs) := by
  induction xs generalizing s with
  | nil => exact valid
  | cons x xs ih =>
    apply ih (step ok x).1
    cases h : candidate p true s x with
    | error => rwa [rejected h]
    | ok t =>
      obtain ⟨_,a,b,rfl,_⟩ := installed ok h
      rw [advance,h]
      exact indexedPut valid _ _ _

theorem indexed (p : Policy α) (xs : List (Change α)) : Indexed (run p true empty xs) :=
  indexedRun (by simp [Consistent,empty]) (by simp [Indexed,empty]) xs

/-- The successful native plan and the sparse reference program start
from their own previous files. Their lengths and addresses may differ. -/
theorem both (ok : Consistent p s) (h : candidate p true s e = .ok t)
    (warm : e.kind.warm) :
    ∃ a b prev ws, ∃ patch : LinkDelta.Patch,
      t.files.reference e.recipe.dst = some a ∧ t.files.native e.recipe.dst = some b ∧
      s.files.native e.recipe.dst = some prev ∧
      Relr.ByteStore.batch (LinkDelta.resize prev b.size) ws = some b ∧
      patch.run ((s.files.reference e.recipe.dst).getD ByteArray.empty) = some a ∧
      rebuild s.files.reference (e.recipe.edit p) = .ok a ∧ Consistent p t := by
  obtain ⟨valid,a,b,rfl,made,fresh⟩ := installed ok h
  obtain ⟨prev,ws,old,_,wrote,_⟩ := made.fast warm
  obtain ⟨u,_,_,sparse,_⟩ := LinkDelta.Dynamic.installed _ _ fresh
  exact ⟨a,b,prev,ws,u.patch,by simp [put,install],by simp [put,install],old,wrote,sparse,fresh,valid⟩

run_cmd do
  for name in [``frame,``exact,``installed,``rejected,``history,``anyPrefix,
      ``current,``survives,``indexed,``both] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end LinkHistoryClients
