import IfuncClaim

/-! What Bald's tables of slots hold for a whole link, in plain types, and that each relocation then has a way to its target. The names are the claim's keys.
Each part of Bald's scan says something about one list here, and `Served` joins them. -/
namespace SystemLink.Stages
open Relr Meaning

/-- **The tables of a link.** -/
structure SlotTables where
  /-- Words of the GOT. The one for the module of this file has the key 0. -/
  words : List (Slot × Key) := []
  /-- Functions of libraries with a PLT entry. -/
  calls : List Key := []
  /-- Names of libraries whose address is in this file: those with a copy, and functions whose PLT entry all modules use. -/
  fixed : List Key := []
  /-- Words of input sections that the loader fills. -/
  filled : List (Section × Nat) := []
  /-- The table of the IFUNCs. -/
  ifuncs : Ifunc.Table := ⟨[],fun _ => none,fun _ => none,fun _ => false⟩

namespace SlotTables
variable (t : SlotTables) (p : Selection)

def slots : Slots := t.ifuncs.project p { words := .ofList t.words, calls := .ofList t.calls, fixed := .ofList t.fixed, filled := .ofList t.filled }

variable {t p}

/-- The table of the IFUNCs adds PLT entries and changes nothing else. -/
theorem project_keeps {u : Ifunc.Table} {s : Slots} :
    (u.project p s).words = s.words ∧ (u.project p s).fixed = s.fixed ∧ (u.project p s).filled = s.filled ∧ ∀ k, s.calls.contains k = true → (u.project p s).calls.contains k = true := by
  unfold Ifunc.Table.project
  induction u.names with
  | nil => exact ⟨rfl,rfl,rfl,fun _ h => h⟩
  | cons j js ih =>
    obtain ⟨a,b,c,d⟩ := ih
    simp only [List.foldr_cons]
    have keep (x : Slots) (e : Key) (direct : Bool) : (Ifunc.Table.record p.plan.place x j e direct).words = x.words ∧ (Ifunc.Table.record p.plan.place x j e direct).fixed = x.fixed ∧
        (Ifunc.Table.record p.plan.place x j e direct).filled = x.filled := by
      unfold Ifunc.Table.record; split <;> exact ⟨rfl,rfl,rfl⟩
    unfold Ifunc.Table.step at a b c d ⊢
    split
    · obtain ⟨a',b',c'⟩ := keep (js.foldr (u.step p.plan.place) s) ‹_› (u.canonical j)
      exact ⟨a'.trans a,b'.trans b,c'.trans c,fun k h => Ifunc.Table.record_call (.inr (d k h))⟩
    · exact ⟨a,b,c,d⟩

theorem word {q : Slot} {k : Key} (h : (q,k) ∈ t.words) : (t.slots p).words.contains (q,k) = true := by
  unfold slots; rw [project_keeps.1]; simpa using h
theorem fixed_ {k : Key} (h : k ∈ t.fixed) : (t.slots p).fixed.contains k = true := by
  unfold slots; rw [project_keeps.2.1]; simpa using h
theorem field {x : Section} {n : Nat} (h : (x,n) ∈ t.filled) : (t.slots p).filled.contains (x,n) = true := by
  unfold slots; rw [project_keeps.2.2.1]; simpa using h
theorem call {k : Key} (h : k ∈ t.calls) : (t.slots p).calls.contains k = true := project_keeps.2.2.2 k (by simpa using h)
theorem stub {k : Key} (h : t.ifuncs.Allocated p.plan.place k True) : Slots.stands p (t.slots p) k = true := (Ifunc.Table.projected h).2 trivial

end SlotTables
end SystemLink.Stages
