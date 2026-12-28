import DriverBoundPair

/-! The retained symbol rows are also the rows used to number visits.
Recover the absence of an extended section table from the successful
object_file call, including at the null and undefined symbols. -/
open Aeneas Aeneas.Std bald_input_parse
namespace LinkReference.Equivalence.DriverProviderPair
open DriverBoundPair DriverBindTables
open DriverPositiveExample.PC (first files)
open DriverProductionCarry (Kept)
open LinkReference.Edited (Lasts lasting Global)
open Relr.Elf.Objects (FileInfo readInfoAs)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

noncomputable def infos (a : Nat) : FileInfo :=
  if a = 0 then caller.choose else callee.choose

theorem left : DriverBoundPair.Read first [zero,DriverBoundPair.entry,demand] 4 (infos 0) := caller.choose_spec
theorem right : DriverBoundPair.Read LinkShared.second [zero,provider] 3 (infos 1) := callee.choose_spec

theorem rows {a : Nat} (lt : a < 2) {j : Nat} {s}
    (row : (infos a).symbols[j]? = some s) :
    (j = 0 ∧ s = zero) ∨ (a = 0 ∧ j = 1 ∧ s = DriverBoundPair.entry) ∨
    (a = 0 ∧ j = 2 ∧ s = demand) ∨ (a = 1 ∧ j = 1 ∧ s = provider) := by
  rw [← Array.getElem?_toList] at row
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · rw [left.symbols] at row
    match j with
    | 0 | 1 | 2 => cases row; simp
    | j+3 => simp at row
  · rw [right.symbols] at row
    match j with
    | 0 | 1 => cases row; simp
    | j+2 => simp at row

theorem small {a : Nat} (lt : a < 2) : (infos a).symbols.size ≤ 2^32 := by
  rw [← Array.length_toList]
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · rw [left.symbols]; decide
  · rw [right.symbols]; decide

theorem bytes {a j : Nat} (lt : a < 2) {s} (row : (infos a).symbols[j]? = some s) :
    (∀ x ∈ s.name, x < 256) ∧ 64 ∉ s.name := by
  rcases rows lt row with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> decide

private def text (b : ByteArray) : Bool :=
  match readInfoAs 8 1 b with
  | .error _ => false
  | .ok f => f.sections[1]?.any fun s => s.index == 1 && lasting s

theorem housed {a j : Nat} (lt : a < 2) {s} (g : Global (infos a) j s) (nz : s.sect ≠ 0) :
    Lasts (infos a) s.sect := by
  have one : s.sect = 1 := by
    rcases rows lt g.1 with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> first | rfl | exact (nz rfl).elim
  have yes : ((infos a).sections[1]?.any fun v => v.index == 1 && lasting v) = true := by
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · have h : text first = true := by decide +kernel
      simpa only [text,left.read] using h
    · have h : text LinkShared.second = true := by decide +kernel
      simpa only [text,right.read] using h
  rw [one]
  right
  cases e : (infos a).sections[1]? with
  | none => simp [e] at yes
  | some v => exact ⟨v,rfl,by simpa [e] using yes⟩

variable {σ : Type} [Foreign σ] [Calls σ] {r : DriverReadJoin.Reader σ (Kept σ)}

theorem noExtra (laws : DriverReadJoin.Contracts r) {n p b f u}
    (reg : DriverGnuDomain.regular b = true) (given : DriverReadJoin.Delivered r n p b f u) :
    (walkFile u).shndx_ext.val = [] := by
  obtain ⟨reads,_,d,a,rfl,_,run,_,_,_,carry,_⟩ := given
  obtain ⟨hs,scan,t,ob,_⟩ := object_run laws.layouts rfl run reads.read
  have none_ : scan.shndx_ext = none := by
    cases e : scan.shndx_ext with
    | none => rfl
    | some q =>
      obtain ⟨j,k⟩ := q
      obtain ⟨lt,z,slot,kind,_⟩ := ob.seen.extra _ _ e
      have l : j.val < hs.sections.val.length := by rwa [ob.repaired.length_eq]
      have eq := (same_kind ((List.forall₂_iff_get.mp ob.repaired).2 j.val l lt)).2.1
      simp only [List.get_eq_getElem] at eq
      obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp slot
      exact ((DriverRawGroups.physical reg ob.headers (List.getElem?_eq_getElem l)).2.1
        ((congrArg UScalar.val eq.symm).trans kind)).elim
  change u.file.shndx_ext.val = []
  rw [carry.shndx_ext,ob.shndx_ext]
  cases e : scan.symtab with
  | none => exact (ob.tables.none_ e).2
  | some i =>
    obtain ⟨_,_,_,_,_,_,no,_⟩ := ob.tables.some_ i e
    exact no none_

#print axioms rows
#print axioms housed
#print axioms noExtra
end LinkReference.Equivalence.DriverProviderPair
