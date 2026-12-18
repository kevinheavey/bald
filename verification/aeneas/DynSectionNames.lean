import LayoutDefaultNames
import DynMergeRust

/-! The Rust test for an exact name or its dot-separated sub-sections.
The byte lists are arbitrary and may include NUL or non-UTF8 bytes. -/
open Aeneas Aeneas.Std Result bald_layout_default_names
namespace Relr.Dynamic.Merge.Extracted

def bytes (s : Slice Std.U8) : Name := s.val.map UScalar.val

theorem same {a b : List Std.U8} :
    (a.map UScalar.val = b.map UScalar.val) ↔ a = b :=
  (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff

private theorem eqSlice (x y : Slice Std.U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 x y = ok (bytes x == bytes y) := by
  have h := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 x y
    (fun a b => by
      change ok (decide (a ≠ b)) ⦃ r => r ↔ a ≠ b ⦄
      simp)
  cases he : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 x y <;>
    rw [he] at h <;> simp at h
  rename_i b
  have eq : b = (bytes x == bytes y) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [bytes,beq_iff_eq,same,Slice.eq_iff] using h
  rw [eq]

theorem starts (x y : Slice Std.U8) :
    core.slice.Slice.starts_with core.cmp.PartialEqU8 x y =
      ok ((bytes y).isPrefixOf (bytes x)) := by
  unfold core.slice.Slice.starts_with
  split
  · rw [eqSlice]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.isPrefixOf_iff_prefix,List.prefix_iff_eq_take,beq_iff_eq,
      bytes,List.length_map,← List.map_take,Slice.from_val,Slice.length]
  · rename_i shorter
    have ne : (bytes y).isPrefixOf (bytes x) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      apply shorter
      simpa [bytes] using (List.isPrefixOf_iff_prefix.mp h).length_le
    rw [ne]

private theorem dot (a b : Name) :
    (a ++ [46]).isPrefixOf b = (a.isPrefixOf b && b[a.length]? == some 46) := by
  induction a generalizing b with
  | nil => cases b <;> simp [List.isPrefixOf_cons_cons]
  | cons x xs ih =>
    cases b <;> simp [List.isPrefixOf_cons_cons, ih, Bool.and_assoc]

theorem sectionPrefix (x y : Slice Std.U8) :
    section_prefix x y = ok (dotted (bytes y) (bytes x)) := by
  simp only [section_prefix, eqSlice, starts, bind_ok, dotted, dot]
  split
  · rename_i h
    rw [eq_of_beq h,beq_self_eq_true,Bool.true_or]
  rename_i h
  have no : (bytes y == bytes x) = false := Bool.eq_false_iff.mpr
    (fun e => h (beq_iff_eq.mpr (eq_of_beq e).symm))
  rw [no,Bool.false_or]
  split
  · rename_i pre
    rw [pre,Bool.true_and]
    change (Aeneas.Std.bind (ok x.val[y.val.length]?)
      (fun o => core.option.PartialEqOption.eq (core.cmp.PartialEqShared core.cmp.PartialEqU8)
        o (some 46#u8))) = _
    rw [bind_ok]
    simp only [bytes,List.length_map,List.getElem?_map]
    cases x.val[y.val.length]? <;> simp [core.option.PartialEqOption.eq]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,beq_iff_eq]
    exact ⟨fun h => h ▸ rfl,fun h => UScalar.eq_of_val_eq h⟩
  · rename_i pre
    simp [pre]

#print axioms sectionPrefix
end Relr.Dynamic.Merge.Extracted
