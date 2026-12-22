import LinkWorkerOrder
import LinkDefiningReader
import LinkReferenceSequenceProofs

/-! Files use their physical input number even when extraction order
differs. The second coordinate is relative to sh_info. Repeated names
can share a global ID without ever sharing a writable file slot. -/
open Aeneas Aeneas.Std LinkObjects LinkPlan LinkResolve
namespace LinkReference.Batch
set_option maxHeartbeats 2800000

abbrev FileSlot := Nat × Nat

def address (x : InputRow) : FileSlot := (x.file,x.index)

private theorem addresses (file : Nat) (xs : List Spelling) :
    (indexRows file xs).map address = (List.range xs.length).map (file, ·) := by
  rw [List.range_eq_range',← List.zipIdx_map_snd 0 xs,indexRows,List.map_map,List.map_map]
  rfl

private theorem member {r : Request} {os : List Object} {p : FileSlot} :
    p ∈ (os.flatMap (rowsOf r)).map address ↔
      some p.1 ∈ os.map Object.fileSlot ∧ p.2 < (inputNames r p.1).length := by
  obtain ⟨file,i⟩ := p
  induction os with
  | nil => simp
  | cons o os ih =>
    rw [List.flatMap_cons,List.map_append,List.mem_append,ih]
    cases slot : o.fileSlot with
    | none => simp [rowsOf,slot]
    | some f =>
      simp only [rowsOf,slot,addresses,List.mem_map,List.mem_range,Prod.mk.injEq,
        List.map_cons,List.mem_cons,Option.some.injEq]
      by_cases eq : file = f
      · subst f
        simp
      · simp [eq,Ne.symm eq]

private theorem separate {os : List Object} (once : (os.map Object.fileSlot).Nodup) (r : Request) :
    ((os.flatMap (rowsOf r)).map address).Nodup := by
  induction os with
  | nil => simp
  | cons o os ih =>
    rw [List.map_cons,List.nodup_cons] at once
    rw [List.flatMap_cons,List.map_append]
    cases slot : o.fileSlot with
    | none => simpa [rowsOf,slot] using ih once.2
    | some f =>
      simp only [rowsOf,slot,addresses,List.nodup_append]
      refine ⟨List.Nodup.map (by intro a b eq; exact (Prod.mk.inj eq).2) List.nodup_range,
        ih once.2,?_⟩
      intro a ha b hb eq
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      subst b
      exact once.1 (slot.symm ▸ (member.mp hb).1)

variable {r : Request} {j : Job}

theorem slot_once (ready : prepare r = .ok j) :
    ((activeRows r j).map address).Nodup := by
  obtain ⟨_,_,sources⟩ := input_declarations ready
  exact separate (Sequence.once sources ((select_exact _ _).mp rfl)) r

theorem slot_iff {p : FileSlot} :
    p ∈ (activeRows r j).map address ↔
      p.1 ∈ Defining.files j ∧ p.2 < (inputNames r p.1).length := by
  rw [activeRows,member,Defining.files,List.mem_filterMap,List.mem_map]

end LinkReference.Batch
