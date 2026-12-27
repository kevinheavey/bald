import IncrementalElfLeadsFixup
import IncrementalElfLeadsRead
import IncrementalElfNamesFound

/-! Ordinary direct PC32 calls after replacement. Repaired sections use
newly written fields. Other sections retain their earlier fields and
virtual base, but the machine bytes at the callee entry may have changed.
The before and after projections both read the concrete call buffers. -/
open Aeneas Aeneas.Std Result IncrementalElfNames
open ChangedNames (Touched Full)
namespace IncrementalElfLeads

/-- For a promotion read the file at the actual returned slot and check
it against the strong symbol. Otherwise use the recorded strong row. -/
noncomputable def selected (s : Scan) (old : Image) (n : Spelling) : Option Row := do
  match s.answers.find? (fun x => decide (x.1 = n)) with
  | some (_,k) =>
    let f ← s.objects[k.val]?
    let r ← (strong (s.candidates n)).head?
    if r.file = f then some r else none
  | none => (strong (rows s.files (old.said n))).head?

variable {s : Scan} {old new : Image} {jobs : List IncrementalElfNames.File} {c : Cmd}
    {p : Patch} {strings : Strings} {sectionAt : Site → Section}

structure Evidence (s : Scan) (old new : Image) (jobs : List IncrementalElfNames.File)
    (c : Cmd) (p : Patch) (strings : Strings) (sectionAt : Site → Section) : Prop where
  scan : CheckedScan s old new jobs
  rule : Ordinary c s.files
  prior : Full c old
  full : Full c new
  success : ∀ n, old.means n ≠ none
  refs : References s old new p strings sectionAt

theorem owner (h : Evidence s old new jobs c p strings sectionAt)
    {site n} (has : p.has site) (use : (new.input site.1).uses site.2 n)
    (check : p.repaired site.1 ∨ Touched old new n) :
    ∃ r, selected s old n = some r ∧ new.means n = some r.place := by
  unfold selected
  cases hit : s.answers.find? (fun x => decide (x.1 = n)) with
  | some pair =>
    obtain ⟨key,k⟩ := pair
    have eq : key = n := by simpa using List.find?_some hit
    subst key
    have answer := List.mem_of_find?_eq_some hit
    obtain ⟨r,slot,_,unique,_,place⟩ := promoted h.scan h.rule h.full answer
    obtain ⟨w,one,_⟩ := accepted.mp (h.scan.ran n k answer)
    have perm := h.scan.inventory n k answer
    rw [reused h.scan.work] at perm
    have both : (strong (s.candidates n)).Perm (strong (rows s.files (new.said n))) := perm.filter _
    rw [one,unique] at both
    have same : w = r := by simpa using both
    subst w
    exact ⟨r,by simp [slot,one],place⟩
  | none =>
    have skip : n ∉ s.answers.map Prod.fst := by
      intro mem
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
      exact (List.find?_eq_none.mp hit x hx) (decide_eq_true eq)
    obtain ⟨_,_,r,_,_,_,one,place,_⟩ :=
      provider h.scan h.rule h.prior h.full h.success h.refs has use check
    rw [retained h.scan skip] at one
    exact ⟨r,by simp [one],place⟩

/-- The retained sections are physically shared. There is no supplied
leads relation for the new patch. -/
structure Output where
  previous : Layout
  current : Layout
  original : Site → Calls
  rewritten : Site → Calls
  entry : Spelling → Std.U64

def before (o : Output) (p : Patch) : Patch :=
  { p with leads := fun site => leads o.previous (o.original site) }

noncomputable def after (o : Output) (p : Patch) : Patch :=
  open Classical in
  { p with leads := fun site => leads o.current (if p.repaired site.1 then o.rewritten site else o.original site) }

/-- The target supplied to a repaired call is the selected body's address.
The fallback is unreachable for checked uses by `owner`. This adapter
does not certify other fields. -/
noncomputable def targets (s : Scan) (old : Image) (l : Layout) (n : Spelling) : Std.U64 :=
  ((selected s old n).map l.address).getD 0#u64

def Matches (calls : Calls) (strings : Strings) (site : Site) (sec : Section) : Prop :=
  calls.site = site ∧ calls.strings = strings ∧ calls.section_ = sec

private theorem matched {calls strings site sec n} (same : Matches calls strings site sec)
    (ref : Refers strings site sec n) : Refers calls.strings calls.site calls.section_ n := by
  rwa [same.1,same.2.1,same.2.2]

variable {o : Output}

/-- All occurrences in the replacement buffer are covered by one ordered
writer run. The layout identifies each submitted symbol independently. -/
structure Rewritten (o : Output) (p : Patch) (s : Scan) (old : Image)
    (strings : Strings) (sectionAt : Site → Section) : Prop where
  input : ∀ site, p.has site → p.repaired site.1 →
    Matches (o.rewritten site) strings site (sectionAt site)
  ran : ∀ site, p.has site → p.repaired site.1 →
    Fixed Applied (o.rewritten site) (targets s old o.current)
  installed : ∀ n r, selected s old n = some r → Body o.current r

theorem wrote (h : Evidence s old new jobs c p strings sectionAt)
    (writes : Rewritten o p s old strings sectionAt) :
    ∀ site n, (after o p).has site → (after o p).repaired site.1 →
      (new.input site.1).uses site.2 n → (after o p).leads site n = new.means n := by
  classical
  intro site n has repaired use
  change p.repaired site.1 at repaired
  obtain ⟨r,picked,place⟩ := owner h has use (.inl repaired)
  have ref := matched (writes.input site has repaired) (h.refs.relocation site has n use (.inl repaired))
  simp only [after,ite_eq_left repaired,place]
  exact read_back exact_fixup (writes.ran site has repaired) ref
    (writes.installed n r picked) (.direct (by simp [targets,picked]))

/-- A caller whose bytes stay in place comes from an earlier successful
writer run. Forwarding is specified by the actual thunk result at that
entry or by an equality of physical addresses. -/
structure Retained (o : Output) (p : Patch) (s : Scan) (old new : Image)
    (strings : Strings) (sectionAt : Site → Section) : Prop where
  ran : ∀ site, p.has site → ¬p.repaired site.1 → Fixed Applied (o.original site) o.entry
  input : ∀ site, p.has site → ¬p.repaired site.1 →
    Matches (o.original site) strings site (sectionAt site)
  redirect : ∀ site n r, p.has site → ¬p.repaired site.1 → (new.input site.1).uses site.2 n →
    Touched old new n → selected s old n = some r →
    Body o.current r ∧ Entry o.current (o.entry n) r
  recorded : ∀ site n, p.has site → ¬p.repaired site.1 → (new.input site.1).uses site.2 n →
    ¬Touched old new n → Refers strings site (sectionAt site) n ∧
      ∃ r, Body o.previous r ∧ Entry o.previous (o.entry n) r ∧
        Body o.current r ∧ Entry o.current (o.entry n) r

theorem reaches (h : Evidence s old new jobs c p strings sectionAt)
    (keep : Retained o p s old new strings sectionAt) :
    ∀ site n, (after o p).has site → ¬(after o p).repaired site.1 →
      (new.input site.1).uses site.2 n → Touched old new n → (after o p).leads site n = new.means n := by
  classical
  intro site n has left use touch
  change ¬p.repaired site.1 at left
  obtain ⟨r,picked,place⟩ := owner h has use (.inr touch)
  obtain ⟨body,entry⟩ := keep.redirect site n r has left use touch picked
  have ref := matched (keep.input site has left) (h.refs.relocation site has n use (.inr touch))
  simp only [after,ite_eq_right left,place]
  exact read_back exact_fixup (keep.ran site has left) ref body entry

theorem stays (priorPatch : Patch) (keep : Retained o p s old new strings sectionAt) :
    ∀ site n, (after o p).has site → ¬(after o p).repaired site.1 →
      (new.input site.1).uses site.2 n → ¬Touched old new n → (after o p).leads site n = (before o priorPatch).leads site n := by
  classical
  intro site n has left use quiet
  change ¬p.repaired site.1 at left
  obtain ⟨useRef,r,oldBody,oldEntry,newBody,newEntry⟩ := keep.recorded site n has left use quiet
  have ref := matched (keep.input site has left) useRef
  have run := keep.ran site has left
  simp only [after,before,ite_eq_right left]
  exact (read_back exact_fixup run ref newBody newEntry).trans (read_back exact_fixup run ref oldBody oldEntry).symm

#print axioms owner
#print axioms wrote
#print axioms reaches
#print axioms stays
end IncrementalElfLeads
