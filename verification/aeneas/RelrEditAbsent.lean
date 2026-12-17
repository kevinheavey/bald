import RelrEditRoute
import RelrLookup

open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Edit
open decode Reader

def needsTable (asked : Bool) (s : Slice Rela) (k : Std.U32) :=
  asked && s.val.any (fun r => decide (packs k r))

private abbrev predicate := without_table.closure.Insts.CoreOpsFunctionFnMutTupleShared1RelaBool

theorem withoutTable (asked : Bool) (s : Slice Rela) (k : Std.U32) :
    without_table asked s k = ok (if needsTable asked s k then none else some s) := by
  let test := fun r => decide (packs k r)
  have pureTest (r) : predicate.call_mut k r = ok (test r, k) := by
    simp [without_table.closure.Insts.CoreOpsFunctionFnMutTupleShared1RelaBool.call_mut,
      eligible, test]
  obtain ⟨rest, found⟩ := search predicate k test pureTest s 0 s.val (by simp)
  unfold core.slice.iter.IteratorSliceIter.find at found
  have any : core.slice.iter.IteratorSliceIter.any predicate ⟨s, 0⟩ k =
      ok (s.val.any test, rest) := by
    simp [core.slice.iter.IteratorSliceIter.any, core.iter.traits.iterator.Iterator.any.default, found]
    generalize s.val = xs
    clear * - xs test
    induction xs with
    | nil => rfl
    | cons x xs ih => cases h : test x <;> simp [List.find?, h, ih]
  unfold predicate test at any
  cases asked <;> simp [without_table, needsTable, core.bool.Bool.then_some, core.slice.Slice.iter, any]
  split <;> simp_all

def required := "a relative relocation needs the packed table the full link had no use for"

set_option maxRecDepth 4096 in
theorem requiredMessage :
    Aeneas.Std.alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr required) = ok required := by
  unfold Aeneas.Std.alloc.string.String.Insts.CoreConvertFromShared0Str.from
  generalize he : String.fromUTF8? _ = out
  have h : out = some required := by rw [← he]; decide +kernel
  rw [h]

end Relr.Extracted.Edit
