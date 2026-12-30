import GuardSearch
import PeRelocationCases

/-! `search_right` for the small link of `PeRelocationCases`: a handler that is registered as `a`, which `/alternatename` makes another name for the import `j`. Its jump is
at 8000. `#guard` runs the search. -/
open Aeneas Aeneas.Std Result bald_pe_image_relocations bald_pe_image_relocations.bald_pe_resolve_target PeLink.Meaning ResolveName PeRelocationCases
namespace GuardSearchExample

/-- Both names mean the jump. -/
def selected : Selected := { object := fun _ => none, file := fun _ => none, names := fun n => if n = "a" ∨ n = "j" then some (.jump "j") else none }
def assigned : Assigned := { part := fun _ _ => none, common := fun _ _ => none, slot := fun _ => none, jump := fun n => if n = "j" then some 8000 else none, cell := fun _ => none,
                             made := fun _ => none, own := fun _ => none, corrections := [] }

private theorem means {n : String} {p : Nat ⊕ Nat} (h : Tables.means assigned selected n = some p) : (n = "a" ∨ n = "j") ∧ p = .inl 8000 := by
  unfold Tables.means at h
  by_cases e : n = "a" ∨ n = "j"
  · refine ⟨e,?_⟩
    simp [selected,e,Assigned.meant,assigned,Tables.value] at h
    exact h.symm
  · simp [selected,e] at h

private theorem a_is : text (one 97#u8) = "a" := by decide +kernel
private theorem j_is : text (one 106#u8) = "j" := by decide +kernel

#guard match (guard.search nowhere (one 97#u8) context false ()).match with
  | .ok (some (.Import a)) => a.val == 8000
  | _ => false

noncomputable abbrev tabled : Tables := GuardSearch.listing context nowhere ()

private theorem equal (q x : Slice Std.U8) : (Slice.Insts.CoreCmpEq core.cmp.EqU8).partialEqInst.eq q x = ok (decide (q = x)) := by
  show core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 q x = _
  rw [core.slice.cmp.PartialEqSlice.eq_u8]
  congr 1
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
  exact ⟨fun h => (Slice.eq_iff _ _).mpr (List.map_injective_iff.mpr (fun _ _ e => UScalar.eq_of_val_eq e) h),fun h => by rw [h]⟩

/-- A map has what the first entry for the name says. -/
private theorem in_names {V : Type} (m : Names V) (q : Slice Std.U8) : inNames m q = ok ((m.entries.find? fun e => decide (q = e.1)).map (·.2)) :=
  std.collections.hash.map.HashMap.get.spec _ _ m q id (fun _ _ => rfl) (equal q)
private theorem in_imports {V : Type} (m : Imports V) (q : Slice Std.U8) : inImports m q = ok ((m.entries.find? fun e => decide (q = e.1)).map (·.2)) :=
  std.collections.hash.map.HashMap.get.spec _ _ m q id (fun _ _ => rfl) (equal q)

macro "found" : tactic => `(tactic| first
  | exact (in_names _ _).trans (congrArg ok (by first | rfl | decide +kernel))
  | exact (in_imports _ _).trans (congrArg ok (by first | rfl | decide +kernel)))

/-- What the lookups find for both names. -/
private theorem a_rows : tabled.definition "a" = none ∧ tabled.absolute "a" = none ∧ tabled.weak "a" = none ∧ tabled.thunk "a" = none ∧ tabled.alternate "a" = some "j" := by
  rw [← a_is,← j_is]
  have d : (tables context).definition (text (one 97#u8)) = none := by unfold tables; dsimp only; rw [ask_ok (o := none) rfl]; rfl
  have b : (tables context).absolute (text (one 97#u8)) = none := by unfold tables; dsimp only; rw [ask_ok (o := none) (by found)]; rfl
  refine ⟨?_,b,?_,?_,?_⟩
  · unfold tabled GuardSearch.listing; dsimp only; rw [d,b,ask_ok (o := none) rfl]; rfl
  · show (ask _ _).map text = _; rw [ask_ok (o := none) (by found)]; rfl
  · show (ask _ _).map _ = _; rw [ask_ok (o := none) (by found)]; rfl
  · show (ask _ _).map text = _; rw [ask_ok (o := some (one 106#u8)) (by found)]; rfl

private theorem j_rows : tabled.definition "j" = none ∧ tabled.absolute "j" = none ∧ tabled.weak "j" = none ∧ tabled.thunk "j" = some 8000 := by
  rw [← j_is]
  have d : (tables context).definition (text (one 106#u8)) = none := by unfold tables; dsimp only; rw [ask_ok (o := none) rfl]; rfl
  have b : (tables context).absolute (text (one 106#u8)) = none := by unfold tables; dsimp only; rw [ask_ok (o := none) (by found)]; rfl
  refine ⟨?_,b,?_,?_⟩
  · unfold tabled GuardSearch.listing; dsimp only; rw [d,b,ask_ok (o := none) rfl]; rfl
  · show (ask _ _).map text = _; rw [ask_ok (o := none) (by found)]; rfl
  · show (ask _ _).map _ = _; rw [ask_ok (o := some 8000#u64) (by found)]; rfl

private theorem jump : Tables.means assigned selected "a" = some (.inl 8000) ∧ Tables.means assigned selected "j" = some (.inl 8000) := by decide +kernel

private theorem none_missing (n : String) : tabled.missing n = false := by
  by_cases there : ∃ s, text s = n
  · obtain ⟨s,rfl⟩ := there
    exact has_ok (b := false) rfl
  · show has _ n = false
    unfold has ask
    rw [dite_eq_right there]
    rfl

theorem fits : tabled.Fits assigned selected where
  definition n v k p is m := by
    rcases (means m).1 with rfl | rfl
    · rw [a_rows.1] at is; cases is
    · rw [j_rows.1] at is; cases is
  absolute n v p _ is m := by
    rcases (means m).1 with rfl | rfl
    · rw [a_rows.2.1] at is; cases is
    · rw [j_rows.2.1] at is; cases is
  missing := none_missing
  base p _ _ m := by rcases (means m).1 with h | h <;> exact absurd h (by decide)
  slot n v p _ _ _ m := by
    rcases (means m).1 with h | h <;>
    · have := congrArg (fun s => s.toList.length) h
      simp at this
  thunk n v p _ _ is m := by
    rcases means m with ⟨rfl | rfl,rfl⟩
    · rw [a_rows.2.2.2.1] at is; cases is
    · rw [j_rows.2.2.2] at is; cases is; rfl
  weak n w p _ is m := by
    rcases (means m).1 with rfl | rfl
    · rw [a_rows.2.2.1] at is; cases is
    · rw [j_rows.2.2.1] at is; cases is
  alternate n w p _ _ no is m := by
    rcases means m with ⟨rfl | rfl,rfl⟩
    · rw [a_rows.2.2.2.2] at is; cases is; exact jump.2
    · rw [j_rows.2.2.2] at no; cases no

/-- **What the search returns is the jump.** -/
theorem listed_right {t : guard.Listed} (run : guard.search nowhere (one 97#u8) context false () = ok (some t)) : (GuardSearch.address t).val = 8000 := by
  have h := GuardSearch.search_right fits run (by rw [a_is]; exact jump.1)
  exact (Sum.inl.inj h).symm

#print axioms listed_right
end GuardSearchExample
