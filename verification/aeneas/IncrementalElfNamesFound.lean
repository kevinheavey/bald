import IncrementalElfNamesBinding
import IncrementalElfNamesReferences

/-! An ordinary strong reference either names a promoted function or
can still use a strong definition of the previous image. -/
open Aeneas Aeneas.Std Result
open bald_resolve_binding.bald_input_types bald_resolve_binding.bald_resolve_types
open LinkBinding.Extracted
open ChangedNames (Full Touched)
namespace IncrementalElfNames

abbrev Patch := ChangedNames.Patched File Spelling

/-- The reference boundary. For an unelected spelling require an old
strong input row, not any statement about the new resolution. -/
structure References (s : Scan) (old new : Image) (p : Patch)
    (strings : Strings) (sectionAt : Site → Section) : Prop where
  relocation : ∀ site, p.has site → ∀ n, (new.input site.1).uses site.2 n →
    p.repaired site.1 ∨ Touched old new n → Refers strings site (sectionAt site) n
  previous : ∀ site, p.has site → ∀ uses, walk strings site (sectionAt site) = ok (some (),uses) →
    ∀ i n, (⟨site,i,n⟩ : Use) ∈ uses →
      p.repaired site.1 ∨ Touched old new n → n ∉ s.answers.map Prod.fst →
      ∃ r ∈ rows s.files (old.said n), r.symbol.weak = false

variable {s : Scan} {old new : Image} {jobs : List File} {c : Cmd}
    {p : Patch} {strings : Strings} {sectionAt : Site → Section}

/-- Recover a single provider in the new command order. The caller and
callee keep their own file ids even when their symbol indices coincide. -/
theorem provider (scan : CheckedScan s old new jobs) (rule : Ordinary c s.files)
    (prior : Full c old) (full : Full c new) (success : ∀ n, old.means n ≠ none)
    (refs : References s old new p strings sectionAt)
    {site n} (has : p.has site) (use : (new.input site.1).uses site.2 n)
    (check : p.repaired site.1 ∨ Touched old new n) :
    ∃ uses i r, walk strings site (sectionAt site) = ok (some (),uses) ∧
      ⟨site,i,n⟩ ∈ uses ∧ strings site.1 i = n ∧
      strong (rows s.files (new.said n)) = [r] ∧ new.means n = some r.place ∧
      (∀ (g : Global) (seed : InputSymbolId), g.strong = 0#u32 →
        replay (rows s.files (new.said n)) (initial g seed .undef) =
          ok (some (initial g r.source .strong))) := by
  obtain ⟨uses,i,walked,heard,key⟩ := reported (refs.relocation site has n use check)
  have unique : ∃ r, strong (rows s.files (new.said n)) = [r] := by
    by_cases asked : n ∈ s.answers.map Prod.fst
    · obtain ⟨⟨k,j⟩,answer,rfl⟩ := List.mem_map.mp asked
      obtain ⟨r,_,_,one,_⟩ := promoted scan rule full answer
      exact ⟨r,one⟩
    rw [retained scan asked]
    obtain ⟨r,mem,global⟩ := refs.previous site has uses walked i n heard check asked
    have inside : r ∈ strong (rows s.files (old.said n)) :=
      List.mem_filter.mpr ⟨mem,by simp [global]⟩
    have before := success n
    rw [prior.binds,rule,resolve] at before
    cases h : strong (rows s.files (old.said n)) with
    | nil => simp [h] at inside
    | cons x xs =>
      cases xs with
      | nil => exact ⟨x,rfl⟩
      | cons => simp [h] at before
  obtain ⟨r,one⟩ := unique
  exact ⟨uses,i,r,walked,heard,key,one,by rw [full.binds,rule,resolve,one],
    fun g seed clean => replay_unique g clean _ r one seed .undef (by decide)⟩

/-- The found field of ChangedNames.Checked. Restrict the traversal and
old-row evidence to sections of the patch. -/
theorem found (scan : CheckedScan s old new jobs) (rule : Ordinary c s.files)
    (prior : Full c old) (full : Full c new) (success : ∀ n, old.means n ≠ none)
    (refs : References s old new p strings sectionAt) :
    ∀ site n, p.has site → (new.input site.1).uses site.2 n →
      p.repaired site.1 ∨ Touched old new n → new.means n ≠ some .missing := by
  intro site n has use check
  obtain ⟨_,_,r,_,_,_,_,eq,_⟩ := provider scan rule prior full success refs has use check
  simp [eq,Row.place]

#print axioms provider
#print axioms found
end IncrementalElfNames
