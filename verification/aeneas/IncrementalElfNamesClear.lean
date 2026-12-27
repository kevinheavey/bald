import IncrementalElfNames

/-! Reuse the old rows outside the work returned by HistoryCoverage.
Match the promoted spelling in each edited occurrence to the index returned
by the owner fold. The discovery order need not be the command order. -/
open Aeneas Aeneas.Std Result
open ChangedNames (Moved Touched Full)
namespace IncrementalElfNames

/-- A mention with no definition has an empty list. An absent name has none. -/
abbrev Image := ChangedNames.Link File Spelling (List Def)
abbrev Cmd := ChangedNames.Command File Spelling (List Def)
abbrev Table := File → Option (List Def)

def rows (files : List File) (table : Table) : List Row :=
  files.flatMap fun f => ((table f).getD []).map (Row.mk f)

noncomputable def reuse (old new : Image) (jobs : List File) (n : Spelling) : Table :=
  fun f => if f ∈ jobs then new.said n f else old.said n f

theorem reused {old new : Image} {jobs : List File}
    (work : ∀ f, Moved old new f → f ∈ jobs) (n : Spelling) :
    reuse old new jobs n = new.said n := by
  classical
  funext f
  unfold reuse
  split
  · rfl
  · rename_i absent
    have same : ¬Moved old new f := fun h => absent (work f h)
    have eq : old.input f = new.input f := Classical.byContradiction fun ne => same (.inl ne)
    have iff : old.loaded f ↔ new.loaded f := Classical.byContradiction fun ne => same (.inr ne)
    simp [ChangedNames.Link.said,eq,iff]

/-- The two file lists are the full-link order and the slice enumerated
by strong_owner. A translation boundary remains at the Rust outer loops
which filter symbol names and test eligibility. Permutation is over entire
rows, including absolute symbol indices, with no deduplication. -/
structure Scan where
  files : List File
  objects : List File
  slot : File → Std.Usize
  candidates : Spelling → List Row
  answers : List (Spelling × Std.Usize)

structure CheckedScan (s : Scan) (old new : Image) (jobs : List File) : Prop where
  work : ∀ f, Moved old new f → f ∈ jobs
  /-- Every edit to a strong row is handled by promotion. Changing a
  reference or a weak definition need not trigger an owner election. -/
  scheduled : ∀ f ∈ jobs, ∀ n, n ∈ s.answers.map Prod.fst ∨
    strong (rows [f] (old.said n)) = strong (rows [f] (new.said n))
  inventory : ∀ n k, (n,k) ∈ s.answers →
    (s.candidates n).Perm (rows s.files (reuse old new jobs n))
  numbered : ∀ n k, (n,k) ∈ s.answers → ∀ r ∈ s.candidates n,
    s.objects[(s.slot r.file).val]? = some r.file
  ran : ∀ n k, (n,k) ∈ s.answers → promote s.slot (s.candidates n) = ok (some k)

/-- Specialize the full-link rule on ordinary definitions. -/
def Ordinary (c : Cmd) (files : List File) : Prop :=
  ∀ n t, c.rule n t = resolve (rows files t)

variable {s : Scan} {old new : Image} {jobs : List File} {c : Cmd}

theorem promoted (scan : CheckedScan s old new jobs) (rule : Ordinary c s.files)
    (full : Full c new) {key k} (answer : (key,k) ∈ s.answers) :
    ∃ r : Row, s.objects[k.val]? = some r.file ∧
      r ∈ s.candidates key ∧ strong (rows s.files (new.said key)) = [r] ∧
      (∃ ds, new.said key r.file = some ds ∧ r.symbol ∈ ds) ∧
      new.means key = some r.place := by
  obtain ⟨r,one,slot⟩ := accepted.mp (scan.ran key k answer)
  have hit : r ∈ strong (s.candidates key) := by simp [one]
  have mem := (List.mem_filter.mp hit).1
  have perm := scan.inventory key k answer
  rw [reused scan.work] at perm
  have unique : strong (rows s.files (new.said key)) = [r] := by
    have same : (strong (rows s.files (new.said key))).Perm (strong (s.candidates key)) :=
      perm.symm.filter _
    rw [one] at same
    exact List.perm_singleton.mp same
  refine ⟨r,by rw [← slot]; exact scan.numbered _ _ answer _ mem,mem,unique,?_,?_⟩
  · obtain ⟨g,_,inside⟩ := List.mem_flatMap.mp (perm.mem_iff.mp mem)
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp inside
    cases h : new.said key g with
    | none => simp [h] at hd
    | some ds => exact ⟨ds,rfl,by simpa [h] using hd⟩
  · rw [full.binds,rule,resolve,unique]

/-- Return the edited occurrence, the actual owner slot, the file in that
slot, and the winning input symbol and place for this very spelling. -/
theorem winner (scan : CheckedScan s old new jobs) (rule : Ordinary c s.files)
    (full : Full c new) {n} (touch : Touched old new n) (asked : n ∈ s.answers.map Prod.fst) :
    ∃ f ∈ jobs, (old.said n f ≠ none ∨ new.said n f ≠ none) ∧
      ∃ (k : Std.Usize) (r : Row), (n,k) ∈ s.answers ∧ s.objects[k.val]? = some r.file ∧
        r ∈ s.candidates n ∧ strong (rows s.files (new.said n)) = [r] ∧
        (∃ ds, new.said n r.file = some ds ∧ r.symbol ∈ ds) ∧
        new.means n = some r.place := by
  obtain ⟨f,moved,said⟩ := touch
  have job := scan.work f moved
  obtain ⟨⟨key,k⟩,answer,rfl⟩ := List.mem_map.mp asked
  obtain ⟨r,h⟩ := promoted scan rule full answer
  exact ⟨f,job,said,k,r,answer,h⟩

/-- An unelected name has the same strong rows in full command order.
Only edited occurrences need a comparison. -/
theorem retained (scan : CheckedScan s old new jobs) {n} (skip : n ∉ s.answers.map Prod.fst) :
    strong (rows s.files (new.said n)) = strong (rows s.files (old.said n)) := by
  have each (f : File) : strong (rows [f] (new.said n)) = strong (rows [f] (old.said n)) := by
    by_cases h : f ∈ jobs
    · exact ((scan.scheduled f h n).resolve_left skip).symm
    have eq := congrFun (reused scan.work n) f
    simp only [reuse,ite_eq_right h] at eq
    simp [strong,rows,eq]
  suffices ∀ fs, strong (rows fs (new.said n)) = strong (rows fs (old.said n)) from this _
  intro fs
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have split (t : Table) : strong (rows (f :: fs) t) = strong (rows [f] t) ++ strong (rows fs t) := by
      simp [rows,strong,List.filter_append]
    rw [split,split,each,ih]

/-- The old link succeeded. The new one can report a duplicate only if
two strong rows survive, which either contradicts that earlier success
or makes the translated election fail. -/
theorem clear (scan : CheckedScan s old new jobs) (rule : Ordinary c s.files)
    (prior : Full c old) (full : Full c new) (success : ∀ n, old.means n ≠ none) :
    ∀ n, Touched old new n → new.means n ≠ none := by
  intro n touch
  by_cases asked : n ∈ s.answers.map Prod.fst
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,eq⟩ := winner scan rule full touch asked
    simp [eq]
  have okOld := success n
  rw [prior.binds,rule,resolve] at okOld
  rw [full.binds,rule,resolve,retained scan asked]
  cases h : strong (rows s.files (old.said n)) with
  | nil => simp
  | cons r rs =>
    cases rs with
    | nil => simp
    | cons => simp [h] at okOld

/-- Losing the last strong definition cannot pass this fragment, even
if a weak fallback remains. Skipping the name would change a strong row.
Electing it instead would require an actual strong winner. -/
theorem lost_refused (rule : Ordinary c s.files) (full : Full c new) {n}
    (had : strong (rows s.files (old.said n)) ≠ [])
    (gone : strong (rows s.files (new.said n)) = []) :
    ¬CheckedScan s old new jobs := by
  intro scan
  by_cases asked : n ∈ s.answers.map Prod.fst
  · obtain ⟨⟨key,k⟩,answer,rfl⟩ := List.mem_map.mp asked
    obtain ⟨_,_,_,one,_⟩ := promoted scan rule full answer
    simp [gone] at one
  exact had ((retained scan asked).symm.trans gone)

#print axioms lost_refused
#print axioms reused
#print axioms promoted
#print axioms winner
#print axioms retained
#print axioms clear
end IncrementalElfNames
