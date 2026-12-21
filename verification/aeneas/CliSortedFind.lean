import CliSorted

/-! The specification uses a linear lower bound. In particular an
insertion point one past the table must never be indexed. -/
open Aeneas Aeneas.Std Result CliText
open bald_driver_options_trie core.slice.Slice
namespace CliSorted
attribute [local implicit_reducible] Str sorted.find.closure

def index (s : Str) (rows : Slice Row) (k : Str) : Nat :=
  rows.val.findIdx (fun r => decide (codes (bytes k) ≤ codes (label s r)))

variable {s : Str} {rows : Slice Row} {k : Str}

theorem bounded : index s rows k ≤ rows.val.length :=
  List.findIdx_le_length

theorem before {i : Nat} (h : i < index s rows k) :
    codes (label s (rows.val[i]'(h.trans_le bounded))) < codes (bytes k) := by
  unfold index at h
  exact lt_of_not_ge (of_decide_eq_false (List.not_of_lt_findIdx h))

theorem atIndex (h : index s rows k < rows.val.length) :
    codes (bytes k) ≤ codes (label s rows.val[index s rows k]) := by
  unfold index at *
  exact of_decide_eq_true (List.findIdx_getElem (w := h))

theorem after (okRows : good s rows) {i : Nat} (h : i < rows.val.length)
    (past : index s rows k < i) :
    codes (bytes k) < codes (label s rows.val[i]) :=
  lt_of_le_of_lt (atIndex (past.trans h)) (increasing okRows (past.trans h) h past)

abbrev compareRow := sorted.find.closure.Insts.CoreOpsFunctionFnMutTupleShared3TupleU16U8BoolOrdering

theorem compareName (r : Row) (h : valid s r) (k : Str) :
    compareRow.call_mut (s,k) r = ok
      ((if codes (label s r) < codes (bytes k) then .lt
        else if label s r = bytes k then .eq else .gt), (s,k)) := by
  obtain ⟨v, value, eq⟩ := read s r h
  simp only [uncurry,
    sorted.find.closure.Insts.CoreOpsFunctionFnMutTupleShared3TupleU16U8BoolOrdering.call_mut, value, bind_ok, ← eq, ← same]
  split
  · rename_i less
    rw [(core.str.traits.OrdStr.cmp_lt v k).mpr less]
    simp only [bind_ok]
  · split
    · rename_i hit
      rw [(core.str.traits.OrdStr.cmp_eq v k).mpr hit]
      simp only [bind_ok]
    · rename_i ge miss
      have ne : codes (bytes v) ≠ codes (bytes k) := by
        simpa [codes, List.map_inj_right (fun a b => UScalar.eq_of_val_eq), ← same] using miss
      rw [(core.str.traits.OrdStr.cmp_gt v k).mpr (lt_of_le_of_ne (le_of_not_gt ge) (Ne.symm ne))]
      simp only [bind_ok]

end CliSorted
