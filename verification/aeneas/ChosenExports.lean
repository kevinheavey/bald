import ChosenNumbers
import ChosenGnu
import PeLinkRows

/-! **The export table that Bald plans is what the claim asks for**, from the requests of objects and of the command to the rows of the table.
See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result bald_pe_export_merge
open bald_pe_export_merge.bald_pe_export_request (ExportRequest)
open PeParts (spelled)
open ParseRun (same)
open ChosenRequest ChosenMaps ChosenFate ChosenMerge ChosenNumbers PeLink.Link PeLink.Meaning
namespace ChosenExports

/-- An entry that Bald's planner of the table gets, as a row of the claim. -/
def row (e : bald_pe_export.Entry) : Row :=
  ⟨spelled e.name.bytes.val,e.noname,e.ordinal.val,match e.forwarder with
    | some n => .inl (spelled n.bytes.val)
    | none => .inr (spelled ((e.target.map (·.bytes.val)).getD e.name.bytes.val))⟩

theorem grants {marks : ExportRequest → List String} {r : ExportRequest} {e : bald_pe_export.Entry} (h : Lists r e) :
    (row e).Grants (wish marks (r,false)) where
  «name» := by simp only [row,wish,h.called]
  nameless := h.nameless
  ordinal := by
    simp only [wish,row]
    cases is : number r with
    | none => rfl
    | some n => simp [h.ordinal n is]
  target := by
    have away := h.forward
    change _ = if ChosenRequest.forward r = true then Sum.inl (spelled r.target.bytes.val) else Sum.inr (spelled r.target.bytes.val)
    simp only [row,h.target]
    by_cases is : ChosenRequest.forward r = true
    · rw [ite_eq_left is] at away ⊢
      obtain ⟨n,leads,text⟩ := Option.map_eq_some_iff.mp away
      rw [leads]
      simp [text]
    · rw [ite_eq_right is] at away ⊢
      rw [Option.map_eq_none_iff.mp away]

/-- What the claim leaves of Bald's requests. -/
def wishes (marks : ExportRequest → List String) (requests : List ExportRequest) (n : Nat) : List Wish :=
  (mergeWindows id ({· with directive := false}) ((told requests n).map (wish marks))).chosen

/-- **For every wish that is left there is one row, and for every row a wish.** The requests of objects are the first `n`. -/
theorem windows_ok {marks : ExportRequest → List String} {requests : alloc.vec.Vec ExportRequest} {n : Std.Usize} {w d w' d' m numbered entries}
    (tells : Faithful marks requests.val) (merged : merge_requests requests n w d = ok (.Ok m,w',d'))
    (counted : assign_ordinals m false = ok (.Ok numbered)) (table : table_entries numbered.deref = ok entries) :
    (∀ x ∈ wishes marks requests.val n.val, ∃ r ∈ entries.val.map row, r.Grants {x with directive := false}) ∧
      ∀ r ∈ entries.val.map row, ∃ x ∈ wishes marks requests.val n.val, r.Grants {x with directive := false} := by
  obtain ⟨once,holds⟩ := windows_merged marks tells merged
  obtain ⟨rs,perm,made⟩ := numbers_ok counted
  have listed_ := entries_ok table (rs := rs) (by rwa [PeBytes.viewed])
  have views : wishes marks requests.val n.val = (left_over marks requests.val n.val).map (wish marks) :=
    (windows_wishes (wish marks) (fun a => (a.1,false)) ({· with directive := false}) _ fun _ => rfl).symm
  have there (r : ExportRequest) : r ∈ rs ↔ ∃ a ∈ left_over marks requests.val n.val, a.1 = r := by
    rw [perm.mem_iff,List.mem_map]
    constructor
    · rintro ⟨e,mem,rfl⟩
      exact ((holds _ _).mp ((held_iff once).mpr ⟨e,mem,rfl,rfl⟩)).2
    · intro found
      obtain ⟨e,mem,_,is⟩ := (held_iff once).mp ((holds (listed r) r).mpr ⟨rfl,found⟩)
      exact ⟨e,mem,is⟩
  rw [views]
  constructor
  · intro x mem
    obtain ⟨a,left_,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,lt,is⟩ := List.getElem_of_mem ((there a.1).mpr ⟨a,left_,rfl⟩)
    have lt' : i < entries.val.length := listed_.length_eq ▸ lt
    have fits := grants (marks := marks) (listed_.get lt lt')
    simp only [List.get_eq_getElem,is] at fits
    exact ⟨_,List.mem_map_of_mem (List.getElem_mem lt'),fits⟩
  · intro r mem
    obtain ⟨e,there',rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,lt,is⟩ := List.getElem_of_mem there'
    have lt' : i < rs.length := listed_.length_eq ▸ lt
    obtain ⟨a,left_,eq⟩ := (there _).mp (List.getElem_mem lt')
    have fits := grants (marks := marks) (listed_.get lt' lt)
    simp only [List.get_eq_getElem,is,← eq] at fits
    exact ⟨_,List.mem_map_of_mem left_,fits⟩

/-- **The same for GNU ld's rules.** -/
theorem gnu_ok {requests : alloc.vec.Vec ExportRequest} {n : Std.Usize} {w w' m numbered entries}
    (plain : ∀ r ∈ requests.val, ChosenGnu.other r = none) (merged : merge_gnu_requests requests n w = ok (.Ok m,w'))
    (counted : assign_ordinals m true = ok (.Ok numbered)) (table : table_entries numbered.deref = ok entries) :
    (∀ x ∈ ChosenGnu.wishes requests.val n.val, ∃ r ∈ entries.val.map row, r.Grants {x with directive := false}) ∧
      ∀ r ∈ entries.val.map row, ∃ x ∈ ChosenGnu.wishes requests.val n.val, r.Grants {x with directive := false} := by
  obtain ⟨_,_,all,none_else,_⟩ := ChosenGnu.gnu_merged plain merged
  obtain ⟨rs,perm,made⟩ := numbers_ok counted
  have listed_ := entries_ok table (rs := rs) (by rwa [PeBytes.viewed])
  constructor
  · intro x mem
    obtain ⟨f,mf,is⟩ := all x mem
    obtain ⟨i,lt,eq⟩ := List.getElem_of_mem (perm.mem_iff.mpr (List.mem_map_of_mem (f := (·.2)) mf))
    have lt' : i < entries.val.length := listed_.length_eq ▸ lt
    have fits := grants (marks := fun _ => []) (listed_.get lt lt')
    simp only [List.get_eq_getElem,eq] at fits
    exact ⟨_,List.mem_map_of_mem (List.getElem_mem lt'),is ▸ fits⟩
  · intro r mem
    obtain ⟨e,there,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,lt,eq⟩ := List.getElem_of_mem there
    have lt' : i < rs.length := listed_.length_eq ▸ lt
    obtain ⟨f,mf,is⟩ := List.mem_map.mp (perm.mem_iff.mp (List.getElem_mem lt'))
    obtain ⟨x,mx,same_⟩ := none_else f mf
    have fits := grants (marks := fun _ => []) (listed_.get lt' lt)
    simp only [List.get_eq_getElem,eq,← is] at fits
    exact ⟨x,mx,same_ ▸ fits⟩

#print axioms windows_ok
#print axioms gnu_ok
end ChosenExports
