import StoredOffsets

/-! The rows of a link are one slice for each file. A write changes the offset of one row. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_order
namespace StoredRows
open StoredOffsets (Id Writes)

abbrev Table := Slice (Slice bald_layout_placement.Placement)
def file (i : Id) : Nat := (show Std.U32 from i.file).val
def sect (i : Id) : Nat := (show Std.U32 from i.section).val

/-- The row of an input. -/
def row (rows : Table) (i : Id) : Option bald_layout_placement.Placement := (rows.val[file i]?).bind (·.val[sect i]?)

/-- The offset in it. -/
def offset (rows : Table) (i : Id) : Option Std.U64 := (row rows i).map (·.offset)

private theorem same_id {i j : Id} (f : file i = file j) (s : sect i = sect j) : i = j := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  have : a = c := UScalar.eq_of_val_eq f
  have : b = d := UScalar.eq_of_val_eq s
  subst_vars; rfl

private theorem wide (x : Std.U32) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by simp

private theorem borrowed {α : Type} {v : Slice α} {i : Std.Usize} {x : α} (at_ : v.val[i.val]? = some x) : v.index_mut_usize i = ok (x,v.set i) := by
  have : v.index_usize i = ok x := by simp [Slice.index_usize,at_]
  unfold Slice.index_mut_usize
  rw [this,bind_tc_ok]

/-- **The write of `Rows`** gives the input its offset. No other row changes, and the row keeps its output section. -/
theorem set_exact (rows : Table) (i : Id) (x : Std.U64) (known : row rows i ≠ none) :
    ∃ new, SlicePlacements.Insts.Bald_layout_bin_orderRows.set_offset rows i x = ok new ∧
      row new i = (row rows i).map ({ · with offset := x }) ∧ ∀ j, j ≠ i → row new j = row rows j := by
  obtain ⟨p,here⟩ := Option.ne_none_iff_exists'.mp known
  obtain ⟨r,outer,inner⟩ := Option.bind_eq_some_iff.mp here
  have lowf := (List.getElem?_eq_some_iff.mp outer).1
  have lows := (List.getElem?_eq_some_iff.mp inner).1
  have f : (UScalar.cast .Usize (show Std.U32 from i.file) : Std.Usize).val = file i := wide _
  have s : (UScalar.cast .Usize (show Std.U32 from i.section) : Std.Usize).val = sect i := wide _
  let fresh := r.set (UScalar.cast .Usize (show Std.U32 from i.section)) { p with offset := x }
  have rowed : fresh.val = r.val.set (sect i) { p with offset := x } := by simp only [fresh,Slice.set_val_eq]; rw [s]
  have table : (rows.set (UScalar.cast .Usize (show Std.U32 from i.file)) fresh).val = rows.val.set (file i) fresh := by simp only [Slice.set_val_eq]; rw [f]
  refine ⟨rows.set (UScalar.cast .Usize (show Std.U32 from i.file)) fresh,?_,?_,fun j ne => ?_⟩
  · unfold SlicePlacements.Insts.Bald_layout_bin_orderRows.set_offset bald_layout_placement.Placements.set_offset bald_input_types.InputSectionId.impl.file bald_input_types.InputSectionId.impl.section
      bald_input_types.FileId.index bald_input_types.SectionId.index
    simp only [bind_ok]
    rw [borrowed (by rw [show (UScalar.cast .Usize i.file : Std.Usize).val = file i from f]; exact outer)]
    simp only [bind_ok,uncurry]
    rw [borrowed (by rw [show (UScalar.cast .Usize i.section : Std.Usize).val = sect i from s]; exact inner)]
    simp only [bind_ok,uncurry]
    rfl
  · rw [here]
    unfold row
    rw [table,List.getElem?_set_self lowf,Option.bind_some,rowed,List.getElem?_set_self lows]; rfl
  · unfold row
    rw [table]
    by_cases same : file j = file i
    · rw [same,List.getElem?_set_self lowf,outer,Option.bind_some,Option.bind_some,rowed,
        List.getElem?_set_ne fun eq => ne (same_id same eq.symm)]
    · rw [List.getElem?_set_ne fun eq => same eq.symm]

private theorem has_row {rows : Table} {i : Id} (known : offset rows i ≠ none) : row rows i ≠ none := fun no => known (by unfold offset; rw [no]; rfl)

/-- It is what `store_exact` asks of the write. -/
theorem writes_exact : Writes SlicePlacements.Insts.Bald_layout_bin_orderRows offset := by
  intro rows i x known
  obtain ⟨new,run,put,keep⟩ := set_exact rows i x (has_row known)
  refine ⟨new,run,?_,fun j ne => by unfold offset; rw [keep j ne]⟩
  obtain ⟨p,here⟩ := Option.ne_none_iff_exists'.mp (has_row known)
  unfold offset; rw [put,here]; rfl

variable {I : Type} {next : core.iter.traits.iterator.Iterator I (Id × Std.U64)}

/-- **`store` gives each input of the iterator its offset in the real table**, and changes no other row. -/
theorem rows_exact {it : I} {pairs : List (Id × Std.U64)} (reads : IteratorStream.Reads next.next it pairs) (rows : Table)
    (once : (pairs.map Prod.fst).Nodup) (known : ∀ e ∈ pairs, offset rows e.1 ≠ none) :
    ∃ new, store SlicePlacements.Insts.Bald_layout_bin_orderRows next rows it = ok new ∧
      (∀ e ∈ pairs, offset new e.1 = some e.2) ∧ ∀ x, x ∉ pairs.map Prod.fst → offset new x = offset rows x :=
  StoredOffsets.store_exact writes_exact reads rows once known

#print axioms writes_exact
#print axioms rows_exact
end StoredRows
