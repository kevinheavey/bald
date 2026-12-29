import DriverFrameStorageEdits
import DriverFrameMatch

/-! The first test in bald_layout_unwind::referenced is an existential
over each object's eh_frame_sections. If no candidate reads target 1,
neither symbol nor relocation iteration runs. The candidate order and
the fallible slow path need no specification in this case. -/
namespace LinkReference.Equivalence.DriverFrameMatch
open DriverFrameStorage

def marked (rows : Table) (j : Index) : Bool :=
  (read rows j).any (fun p => p.outSec.toNat == 1)

def referenced (rows : Table) (candidates : List Index) (slow : Unit → Option Bool) :
    Option Bool :=
  if candidates.any (marked rows) then slow () else some false

theorem unmarked {rows : Table} (safe : Valid rows) (j : Index) :
    marked rows j = false := by
  unfold marked
  cases hit : read rows j with
  | none => rfl
  | some p =>
    have h := safe j p hit
    simp only [DriverFrameChoice.Decodes,view] at h
    have ne : p.outSec.toNat ≠ 1 := by omega
    simp [ne]

theorem miss {rows : Table} (safe : Valid rows) (js : List Index) (slow : Unit → Option Bool) :
    referenced rows js slow = some false := by
  simp [referenced,List.any_eq_true,unmarked safe]

#print axioms unmarked
#print axioms miss
end LinkReference.Equivalence.DriverFrameMatch
