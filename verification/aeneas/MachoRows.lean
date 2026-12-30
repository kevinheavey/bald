import Straight
import LoopInverse
import MachoSectionMerge

/-! The table of placements: each object has a row, and each of its atoms an entry there. -/
open Aeneas Aeneas.Std Result bald_macho_section_merge
open LoopInverse (step got)
namespace MachoRows
set_option linter.unusedSimpArgs false

/-- Where the atom of an object is: a section, and an offset in it. -/
def look (p : bald_macho_core.MachoPlacements) (o k : Nat) : Option bald_macho_core.Placement := ((show List (List (Option bald_macho_core.Placement)) from p.entries)[o]?.bind (·[k]?)).join

theorem wide (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]; scalar_tac

/-- **Storing a place.** -/
theorem set_is {p p' : bald_macho_core.MachoPlacements} {atom : bald_macho_ids.AtomId} {v : Option bald_macho_core.Placement} (run : bald_macho_core.MachoPlacements.set p atom v = ok p') :
    ∀ o k, look p' o k = if o = atom.object.val ∧ k = atom.section.val then v else look p o k := by
  unfold bald_macho_core.MachoPlacements.set at run
  simp only [bald_macho_ids.AtomId.impl.object,bald_macho_ids.ObjectId.index,bald_macho_ids.AtomId.impl.section,bald_macho_ids.InputSectionId.index,lift,bind_ok,
    bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexMutUsizeSlice.index_mut] at run
  obtain ⟨⟨s,back⟩,lent,run⟩ := step run
  rw [wide] at lent
  cases row : (show List (List (Option bald_macho_core.Placement)) from p.entries)[atom.object.val]? with
  | none => simp only [row] at lent; simp at lent
  | some r =>
  simp only [row] at lent
  split at lent
  swap
  · simp at lent
  rename_i long
  obtain ⟨rfl,rfl⟩ : _ = s ∧ _ = back := by simpa using got lent
  obtain ⟨s1,upd,run⟩ := step run
  obtain rfl := got run
  have small : atom.section.val < r.length := by
    by_contra out
    unfold Slice.update at upd
    simp [wide,List.getElem?_eq_none (Nat.le_of_not_lt out)] at upd
  obtain ⟨s2,upd2,s2_⟩ := Straight.result (Slice.update_spec (Slice.from r long) (UScalar.cast .Usize atom.section) v (by rw [wide]; simpa using small))
  obtain rfl := got (upd2.symm.trans upd)
  have s2_ : s2.val = r.set atom.section.val v := by rw [s2_]; simp [wide]
  have inside := (List.getElem?_eq_some_iff.mp row).1
  intro o k
  show (((show List (List (Option bald_macho_core.Placement)) from p.entries).set atom.object.val s2.val)[o]?.bind (·[k]?)).join = _
  rw [s2_,look]
  by_cases same : o = atom.object.val
  · subst same
    rw [List.getElem?_set_self inside,row]
    by_cases here_ : k = atom.section.val
    · subst here_; simp [small]
    · simp [here_,List.getElem?_set,show ¬ atom.section.val = k from fun e => here_ e.symm]
  · simp [same,List.getElem?_set,show ¬ atom.object.val = o from fun e => same e.symm]

/-- **Reading a place.** -/
theorem get_is {p : bald_macho_core.MachoPlacements} {atom : bald_macho_ids.AtomId} {v : Option bald_macho_core.Placement} (run : bald_macho_core.MachoPlacements.get p atom = ok v) :
    v = look p atom.object.val atom.section.val := by
  unfold bald_macho_core.MachoPlacements.get at run
  simp only [bald_macho_ids.AtomId.impl.object,bald_macho_ids.ObjectId.index,bald_macho_ids.AtomId.impl.section,bald_macho_ids.InputSectionId.index,lift,bind_ok,
    bald_ragged_table.RaggedTable.get,wide] at run
  rw [look]
  cases row : (show List (List (Option bald_macho_core.Placement)) from p.entries)[atom.object.val]? with
  | none =>
    simp only [row] at run
    simp [core.option.Try.branch,core.option.FromResidual.from_residual] at run
    rw [← run]; rfl
  | some r =>
  simp only [row] at run
  split at run
  swap
  · simp at run
  simp only [bind_ok,core.option.Try.branch,core.slice.Slice.get,Slice.getElem?_Usize_eq,wide] at run
  simp only [Option.bind_some]
  have run := run.symm
  simp [core.option.Option.copied,core.option.OptionOption.flatten,core.option.Option.Insts.CoreMarkerCopy,bald_macho_core.Placement.Insts.CoreMarkerCopy] at run
  exact run

/-- A new table has no places. -/
theorem new_is {T I : Type} {inst : core.iter.traits.collect.IntoIterator T Std.Usize I} {counts : T} {p : bald_macho_core.MachoPlacements} (run : bald_macho_core.MachoPlacements.new inst counts = ok p) :
    ∀ o k, look p o k = none := by
  unfold bald_macho_core.MachoPlacements.new bald_ragged_table.RaggedTable.filled at run
  obtain ⟨t,made,run⟩ := step run
  obtain ⟨_,_,made⟩ := step made
  obtain ⟨sizes,_,made⟩ := step made
  obtain rfl := got made
  obtain rfl := got run
  intro o k
  show ((sizes.map _)[o]?.bind (·[k]?)).join = _
  rw [List.getElem?_map]
  cases sizes[o]? with
  | none => rfl
  | some n =>
    simp only [Option.map_some,Option.bind_some,List.getElem?_replicate]
    split <;> rfl

end MachoRows
