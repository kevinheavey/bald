import LinkReferenceSystemLimits
import LinkEvaluate

/-! Constructor equations for the reference archive test. Groups can be
nested and an archive contributes its members regardless of whole-archive
mode. No selection or symbol-table hypotheses are needed. -/

section
reach members from LinkReferenceSystemLimits in LinkReference.System
private abbrev walkRows : SystemLink.Input → List SystemLink.ObjectFile := members

private theorem walk_eq (x : SystemLink.Input) : walkRows x = match x with
    | .archive fs _ => fs.toList
    | .group xs => xs.flatMap walkRows
    | _ => [] := by
  cases x <;> simp [walkRows,members]

namespace LinkReference.Equivalence.DriverArchiveVoid
open SystemLink

/-- The private traversal used by System.passed. -/
abbrev rows : Input → List ObjectFile := walkRows

theorem archive (fs : Array ObjectFile) (whole : Bool) :
    rows (.archive fs whole) = fs.toList := walk_eq (.archive fs whole)

theorem group (xs : List Input) :
    rows (.group xs) = xs.flatMap rows := walk_eq (.group xs)

theorem object (u : ObjectFile) :
    rows (.object u) = [] := by rw [rows,walk_eq]

theorem shared (f : SharedFile) (needed : Bool) :
    rows (.shared f needed) = [] := by rw [rows,walk_eq]

theorem behind (f : SharedFile) :
    rows (.behind f) = [] := by rw [rows,walk_eq]

theorem asks (name : String) :
    rows (.asks name) = [] := by rw [rows,walk_eq]

theorem directObjects (us : List ObjectFile) :
    (us.map Input.object).flatMap rows = [] := by
  rw [List.flatMap_map]
  simp [object]

inductive ArchiveFree : Input → Prop where
  | object (u) : ArchiveFree (.object u)
  | shared (f needed) : ArchiveFree (.shared f needed)
  | behind (f) : ArchiveFree (.behind f)
  | asks (name) : ArchiveFree (.asks name)
  | group (xs) : (∀ x ∈ xs, ArchiveFree x) → ArchiveFree (.group xs)

theorem empty {x} (h : ArchiveFree x) : rows x = [] := by
  induction h with
  | object u => exact object u
  | shared f needed => exact shared f needed
  | behind f => exact behind f
  | asks name => exact asks name
  | group xs _ ih => rw [group,List.flatMap_eq_nil_iff]; exact ih

theorem passed {xs : List Input} (h : ∀ x ∈ xs, ArchiveFree x) (p : Meaning.Selection) :
    System.passed xs p = false := by
  have no : xs.flatMap rows = [] := List.flatMap_eq_nil_iff.mpr fun x hx => empty (h x hx)
  unfold System.passed
  unfold rows walkRows at no
  rw [no]
  simp

#print axioms directObjects
#print axioms passed
end LinkReference.Equivalence.DriverArchiveVoid
end
