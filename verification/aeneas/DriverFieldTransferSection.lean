import DriverFieldTransfer
import SectionMeans

/-! When the share is the whole section and there is just the PC32,
the row's slice equation also discharges the two unchanged gaps. -/
open Aeneas Aeneas.Std SystemLink SystemLink.Meaning FieldsWritten SectionMeans
namespace DriverFieldTransfer

theorem single {c : Case} {i base p : Nat} {s bs : List Std.U8} {r : Reloc}
    (placed : Placed c (c.data i) base p) (quiet : c.view.writes c.bytes = [])
    (one : (c.data i).relocs = #[r]) (code : r.code = 2)
    (input : (List.range (c.data i).size).map (Relr.Elf.bytes (c.data i).data) = s.map (·.val))
    (width : bs.length = 4) (copy : Stored c base (s.setSlice! r.offset bs))
    (field : c.field base c.program.atoms[i]!.file (c.data i) r pc = some (r.offset,4)) :
    c.holds i base = true := by
  have len : (c.data i).size = s.length := by simpa using congrArg List.length input
  obtain ⟨q, near, same⟩ := copy
  rw [List.length_setSlice!, ← len, placed.near] at near
  cases near
  refine SectionMeans.holds (start := none) (keeps := fun _ => false)
    (joins := fun _ => false) (what := fun _ => (r.offset,4)) placed ?_ (fun _ => rfl) ?_
    (fun j h => by cases j <;> cases h) ?_ (by simp [quiet])
  · intro j lt
    rw [one] at lt
    have : j = 0 := by simp at lt; omega
    subst j
    simp [one, anchors, code]
  · intro j lt _
    rw [one] at lt
    have : j = 0 := by simp at lt; omega
    subst j
    rw [one]
    change Good _ _ _ _ _ _ r _ false (r.offset,4)
    unfold Good
    rw [code]
    exact ⟨rfl, pc, rfl, field⟩
  · intro j lt
    by_cases changed : r.offset ≤ j ∧ j < r.offset + 4
    · left
      rw [one]
      exact ⟨(r.offset,4), by simp [SectionMeans.list, taken], changed⟩
    right
    have inside : j < s.length := by omega
    have byte := congrArg (fun l : List Nat => l[j]?) input
    simp [lt, inside] at byte
    rw [same j (by rw [List.length_setSlice!]; exact inside), List.getElem_setSlice!_same _ _ _ _ (by omega)]
    exact byte.symm

#print axioms single
end DriverFieldTransfer
