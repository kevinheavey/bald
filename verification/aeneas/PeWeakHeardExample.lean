import PeWeakHeard
import PeWeakGnuExample

/-! For the files of `PeWeakExample`, Bald's aliases of `n` are the weak definitions of the link. The first file's other weak names aren't asked for. -/
open Aeneas Aeneas.Std Result bald_pe_weak
open PeLink
open PeWeakRust PeWeakExample
open PeLinkChosenExample.Twice (first second)
namespace PeWeakHeardExample

def asked (m : String) : Bool := m == "n"

theorem others : asked (PeParts.spelled f1.name.val) = false ∧ asked (PeParts.spelled m1.name.val) = false := by
  simp only [f1,m1,bytes,Slice.from_val]
  decide

theorem lined : Lined objects seen asked (groups.val.map (·.val)) [.object first,.object second] := by
  have n1_ : asked (PeParts.spelled n1.name.val) = true := by rw [PeWeakClaimExample.spelled_n]; rfl
  have n2_ : asked (PeParts.spelled n2.name.val) = true := n1_
  have is : groups.val.map (·.val) = [[n1,f1,m1],[n2]] := by simp [groups]
  rw [is]
  refine .object ?_ (.object ?_ .done)
  · unfold Shown
    rw [show [n1,f1,m1].filter (fun a => asked (PeParts.spelled a.name.val)) = [n1] by simp [n1_,others],
      show (List.range first.symbols.size).filter (weak_row asked first) = [0] by decide]
    exact .cons ⟨_,_,_,rfl,PeWeakClaimExample.spelled_n.symm,rfl,rfl,rfl,PeWeakClaimExample.seen1,
      ⟨fun h => (PeWeakClaimExample.no_zero n1 (indexed (by decide)) h).elim,fun h => by cases h.1⟩⟩ .nil
  · unfold Shown
    rw [show [n2].filter (fun a => asked (PeParts.spelled a.name.val)) = [n2] by simp [n2_],
      show (List.range second.symbols.size).filter (weak_row asked second) = [0] by decide]
    exact .cons ⟨_,_,_,rfl,PeWeakClaimExample.spelled_n.symm,rfl,rfl,rfl,PeWeakClaimExample.seen2,
      ⟨fun h => (PeWeakClaimExample.no_zero n2 (indexed (by decide)) h).elim,fun h => by cases h.1⟩⟩ .nil

/-- **Bald hears both definitions**, for LINK and for GNU ld. -/
theorem hears : ∃ r : Resolved, r.Built ∧ r.files = #[.object first,.object second] ∧
    List.Forall₂ (Tells objects seen) (named n1.name (heard objects true PeWeakExample.code (groups.val.map (·.val)).flatten)) (r.weaksOf (PeParts.spelled n1.name.val)) ∧
    List.Forall₂ (Tells objects seen) (named n1.name (kept_gnu objects PeWeakExample.code (groups.val.map (·.val)).flatten)) (r.weaksOf (PeParts.spelled n1.name.val)) := by
  obtain ⟨r1,r,ran1,ran,files,_⟩ := PeLinkChosenExample.Twice.loaded
  have lined : Lined objects seen asked (groups.val.map (·.val)) r.files.toList := by rw [files]; exact lined
  have n1_ : asked (PeParts.spelled n1.name.val) = true := by rw [PeWeakClaimExample.spelled_n]; rfl
  refine ⟨r,.load (.load (.start false .alias) ran1) ran,files,heard_tells lined n1_ fun a mem => ?_,heard_tells_gnu lined n1_ PeWeakGnuExample.no_import⟩
  -- What is heard of the name is all that there is of it.
  have all : named n1.name (groups.val.map (·.val)).flatten = [n1,n2] := PeWeakGnuExample.both
  rw [all] at mem
  have there : a ∈ named n1.name (heard objects true PeWeakExample.code (groups.val.map (·.val)).flatten) := by
    rw [show named n1.name (heard objects true PeWeakExample.code (groups.val.map (·.val)).flatten) = [n1,n2] from heard_n]; exact mem
  simpa using (List.mem_filter.mp (List.mem_filter.mp there).1).2

#print axioms hears
end PeWeakHeardExample
