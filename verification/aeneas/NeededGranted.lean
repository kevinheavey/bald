import NeededImports

/-! The needed imports in the words of the claim about PE links. They are import records of the link, and the planners of both tables may have them. -/
open Aeneas Aeneas.Std Result bald_pe_import_selection
open bald_coff_archive (ShortImport)
open chosen (Chosen)
open PeParts
open PeLink.Meaning (ImportNeed)
open NeededImports
namespace NeededGranted

/-- The same row in the translation of `bald-pe-import`. -/
def there (n : Needed) : _root_.bald_pe_import.Needed := ⟨⟨n.dll.bytes⟩,⟨n.symbol.bytes⟩,⟨n.name.bytes⟩,n.hint,n.by_ordinal⟩

/-- A row in plain types. -/
def need (n : Needed) : ImportNeed := ImportGranted.need (there n)

/-- What the reader of import libraries owes for a record: its names fit in memory and have no zero byte. -/
structure Sound (i : ShortImport) : Prop where
  dll : i.dll.bytes.val.length < 2^62 ∧ Clean i.dll.bytes.val
  called : i.import_name.bytes.val.length < 2^62 ∧ (i.name_type.val ≠ 0 → Clean i.import_name.bytes.val)

/-- **The planners may have any part of the needed imports**, in any order. -/
theorem good_ok {records : ShortImport → Prop} {c : Chosen} (h : Kept records c) (sound : ∀ i, records i → Sound i) {all part : List Needed}
    (perm : all.Perm c.needed.val) (sub : part.Sublist all) : ImportPlanned.Good (part.map there) := by
  have from_ : ∀ n ∈ part, ∃ i, records i ∧ n = row i := fun n mem => h.rows n (perm.mem_iff.mp (sub.subset mem))
  refine ⟨fun n mem => ?_,fun n mem => ?_,?_⟩
  · obtain ⟨n,inside,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,is,rfl⟩ := from_ n inside
    have := (sound i is).called
    exact ⟨this.1,fun ord => this.2 (by simpa [there,row] using ord)⟩
  · obtain ⟨n,inside,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,is,rfl⟩ := from_ n inside
    exact (sound i is).dll
  · rw [List.pairwise_map]
    refine ((perm.pairwise_iff fun h => Ne.symm h).mpr h.once |>.sublist sub).imp fun {a b} ne eq => ne ?_
    exact same_name.mpr (congrArg (fun x : _root_.bald_pe_import.bstr.bstring.BString => x.bytes.val) eq)

/-- What the reader of import libraries says of a record of the link. -/
def Means (l : PeLink.Meaning.Link) (i : ShortImport) : Prop :=
  ∃ (f : Nat) (r : PeLink.ImportFile), l.resolved.files[f]? = some (.import r) ∧ need (row i) = ⟨r.library,r.symbol,r.source⟩

/-- **Every need is an import record of the link.** -/
theorem from_ok {l : PeLink.Meaning.Link} {records : ShortImport → Prop} {c : Chosen} (h : Kept records c) (means : ∀ i, records i → Means l i)
    {part : List Needed} (sub : ∀ n ∈ part, n ∈ c.needed.val) : ImportNeed.From l (part.map need) := by
  intro n mem
  obtain ⟨n,inside,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,is,rfl⟩ := h.rows n (sub n inside)
  exact means i is

private theorem lower_inj {a b : List Std.U8} (h : (spelled a).toLower = (spelled b).toLower) : ImportGroups.lower a = ImportGroups.lower b := by
  rw [ImportPlanned.lowered,ImportPlanned.lowered] at h
  have h := congrArg String.toList h
  rw [String.toList_ofList,String.toList_ofList] at h
  have small : ∀ l : List Std.U8, ∀ n ∈ ImportGroups.lower l, n < 256 := by
    intro l n mem
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
    have := c.hmax
    have : c.val < 256 := this
    split <;> omega
  have back : ∀ l : List Nat, (∀ n ∈ l, n < 256) → (l.map Char.ofNat).map Char.toNat = l := by
    intro l all
    rw [List.map_map]
    refine (List.map_congr_left fun n mem => ?_).trans (List.map_id l)
    have := all n mem
    simp only [Function.comp,id]
    rw [Char.toNat_ofNat,ite_eq_left (by simp only [Nat.isValidChar]; omega)]
  rw [← back _ (small a),← back _ (small b),h]

/-- **The two lists are those that the option asks for.** -/
theorem sorted_out {l : PeLink.Meaning.Link} {needed : alloc.vec.Vec Needed} {late : Slice String} {delayed early}
    (ran : chosen.split_late needed late = ok (delayed,early))
    (options : l.options.delayed = late.val.map fun s => (spelled (alloc.string.String.bytes s)).toLower) :
    ImportNeed.Split l (early.val.map need) (delayed.val.map need) := by
  classical
  obtain ⟨one,two⟩ := NeededImports.split_ok ran
  have asked (n : Needed) : l.options.delayed.contains (need n).library.toLower = true ↔ Late late.val n := by
    rw [options,List.contains_iff_mem,List.mem_map]
    unfold Late
    refine exists_congr fun s => and_congr_right fun _ => ⟨lower_inj,fun h => ?_⟩
    change _ = (spelled n.dll.bytes.val).toLower
    rw [ImportPlanned.lowered,ImportPlanned.lowered,h]
  refine ⟨fun n mem => ?_,fun n mem => ?_⟩
  · obtain ⟨n,inside,rfl⟩ := List.mem_map.mp mem
    rw [two] at inside
    have no : ¬Late late.val n := by simpa using (List.mem_filter.mp inside).2
    exact Bool.eq_false_iff.mpr fun h => no ((asked n).mp h)
  · obtain ⟨n,inside,rfl⟩ := List.mem_map.mp mem
    rw [one] at inside
    exact (asked n).mpr (by simpa using (List.mem_filter.mp inside).2)

#print axioms good_ok
#print axioms from_ok
#print axioms sorted_out
end NeededGranted
