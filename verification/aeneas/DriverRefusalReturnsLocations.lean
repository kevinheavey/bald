import DriverDiagnosticRoom

/-! A hit in the first-use map for a one-record job identifies the whole
location list, including its untruncated count. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverRefusalReturns
open bald_undefined_diagnose bald_undefined_collect DriverDiagnosticRoom
open bald_input_types (ObjectFile)
variable {σ : Type} [Foreign σ] [Calls σ]

theorem oneLocation {inputs : Inputs (σ := σ)} {has noload files first dead all}
    {rows : ObjectFile (σ := σ) → Nat → List bald_elf_abi.Rela}
    (gnu : inputs.ld_lld = false)
    (decoded : ∀ obj ∈ inputs.files.val, Decoded obj (rows obj))
    (single : (inputs.files.val.map (fileCount rows)).sum ≤ 1)
    (read : Read inputs has noload files)
    (joinedRun : join files inputs.ld_lld = ok (first,dead,all))
    {k pos} (hit : (k,pos) ∈ joined 0 files.val) :
    look first k = some pos.1 ∧ ∃ l, look all k = some l ∧ l.sites.val = [pos] ∧ l.count.val = 1 := by
  have bound := (readBound gnu decoded read).trans single
  obtain ⟨first',dead',all',ran,lists,_⟩ :=
    join_exact files inputs.ld_lld (bound.trans (by scalar_tac))
  have eq : (first,dead,all) = (first',dead',all') := by simpa using joinedRun.symm.trans ran
  cases eq
  have mem : pos ∈ sites (joined 0 files.val) k :=
    List.mem_map.mpr ⟨(k,pos),List.mem_filter.mpr ⟨hit,by simp⟩,rfl⟩
  have nonempty : sites (joined 0 files.val) k ≠ [] := by
    intro e; rw [e] at mem; cases mem
  obtain ⟨l,found,places,count⟩ := lists.some_ _ nonempty
  have small := (few _ k).trans bound
  cases h : sites (joined 0 files.val) k with
  | nil => exact False.elim (nonempty h)
  | cons site rest =>
    simp [h] at small
    subst rest
    rw [h] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨by simp [lists.first,h],l,found,by simpa [gnu,h] using places,by simpa [h] using count⟩

#print axioms oneLocation
end LinkReference.Equivalence.DriverRefusalReturns
