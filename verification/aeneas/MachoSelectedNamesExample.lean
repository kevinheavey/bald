import MachoSelectedNames
import MachoSymbolsExample
import MachoNamesExample

/-! What Bald reads and chooses for the two objects of `MachoSmallNames`, with two aliases and the stub of a selector, is `Selected.Fits`. -/
open Aeneas Aeneas.Std Result
open MachoLink MachoLink.Bald MachoLink.Meaning
open MachoSmallNames MachoSymbolsExample MachoSelected
namespace MachoSelectedNamesExample

def read : List Candidate := [.new mainFile.path (.ok mainFile) true 0,.new bFile.path (.ok bFile) true 0]

/-- Files without unwind records stay as they are. -/
theorem explicit_main : mainFile.explicit = .ok mainFile := by cbv
theorem explicit_b : bFile.explicit = .ok bFile := by cbv

theorem ordered : Ordered link.job false read files _root_.id where
  from_ := from_
  files i c h := by
    match i with
    | 0 => cases h; exact ⟨_,_,rfl,rfl,explicit_main⟩
    | 1 => cases h; exact ⟨_,_,rfl,rfl,explicit_b⟩
    | i+2 => cases h
  own i le lt := by
    match i with
    | 0 | 1 => exact absurd le (by decide)
    | 2 => exact .inl rfl
    | 3 => exact .inr ⟨_,rfl,rfl⟩
    | i+4 => exact absurd lt (by simp [files])

/-- **All steps from the files to the names** hold for this link. -/
theorem all_fit : ∃ now, (selected now).Fits link := by
  obtain ⟨id,inj⟩ := numbered
  obtain ⟨_,_,_,last,_,_,_,is,al,al2⟩ := cleared
  have start_ : ∀ n, n = "_al" ∨ n = "_al2" → MachoNameTables.start storage last elsewhere n = none := by
    rintro n (rfl | rfl)
    · simp [MachoNameTables.start,storage,elsewhere,stub,al]
    · simp [MachoNameTables.start,storage,elsewhere,stub,al2]
  obtain ⟨now,parked,_,settled⟩ := MachoAliasChains.settle_is MachoNamesExample.copy MachoNamesExample.follows_ MachoNamesExample.parks (pairs := MachoNamesExample.pairs) (q := .from [0#usize,1#usize] (by scalar_tac))
    (by simp [MachoNamesExample.pairs_val]) (by simp [MachoNamesExample.pairs_val]; scalar_tac) (by simp [MachoNamesExample.pairs_val]; rfl) (MachoNameTables.start storage last elsewhere) (fun _ => [])
    (by rw [MachoNamesExample.pairs_val]; simp [start_]) fun _ => rfl
  refine ⟨now,MachoSelectedNames.selected_fits ordered rfl (held := held) (fun i c f h file => ?_) ?_ ?_ (sym := sym) (fun o k y h => ?_) (objects now).long inj (apart id) (counted id now) (usual now) Function.injective_id
    (begins inj now) (headers := [header]) (used := fun n => n != "_n") (fun n plain => is n (unlisted n plain)) (fun n h => .inl (by simpa using h)) (fun k h => ⟨header,by decide,(List.mem_singleton.mp h).symm⟩)
    (fun n h _ => headers_known now n h) (headers_free inj) (fun i j p s t file at_ _ loc => (symbols_are file at_).2 t loc) (alone now) exact (fun g _ t a => congrArg Referent.global (follows _ _ a))
    (pairs := MachoNamesExample.pairs.val) ?_ ?_ settled (fun _ => rfl) ?_⟩
  · have lt : i < 2 := (List.getElem?_eq_some_iff.mp h).1
    refine means i lt f ?_
    match i, lt with
    | 0, _ => cases h; cases file; rfl
    | 1, _ => cases h; cases file; rfl
  · funext f
    match f with
    | 0 | 1 => rfl
    | f+2 =>
      change none = objectOf _root_.id 2 (f+2)
      cases h : objectOf _root_.id 2 (f+2) with
      | none => rfl
      | some i => obtain ⟨lt,e⟩ := objectOf_some h; simp at e; omega
  · intro o k
    match o, k with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7 => rfl
    | 0, k+8 => rfl
    | 1, 0 | 1, 1 => rfl
    | 1, k+2 => rfl
    | o+2, k => rfl
  · obtain ⟨r,a,b,_⟩ := ((objects now).rows o k y).mp h; exact ⟨r,a,b⟩
  · intro t a
    rw [MachoNamesExample.pairs_val]
    change _ ↔ ∃ real alias_, resolved.aliased alias_ = some real ∧ _
    simp only [aliased_is,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false,_root_.id]
    constructor
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact ⟨_,_,rfl,rfl,rfl⟩
      · exact ⟨_,_,rfl,rfl,rfl⟩
    · rintro ⟨real,name_,h,rfl,rfl⟩
      split at h
      · cases h; rename_i h; exact .inr ⟨rfl,h⟩
      · split at h
        · cases h; rename_i h; exact .inl ⟨rfl,h⟩
        · cases h
  · rw [MachoNamesExample.pairs_val]; simp [start_]
  · intro n h
    change Dropped (resolved.follow n) at h
    change Dropped n
    rw [follow_is] at h
    split at h
    · simp [Dropped,headerNames] at h
    · exact h

#print axioms all_fit
end MachoSelectedNamesExample
