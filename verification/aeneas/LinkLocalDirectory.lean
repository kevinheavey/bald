import LinkLocalPrefix
import LinkDefiningSite
import LinkEagerDirectory

/-! Read the local visitor's entire placement vector from the eager
context. Both Rust translations now see the same outer file slot and
identical out_sec and offset fields in every inner row. -/
open Aeneas Aeneas.Std Result
open Locals LinkPlan LinkObjects LinkLayout LinkResolve Relr.Elf Relr.Elf.Objects
open LinkReference.Batch LinkReference.Defining LinkReference.Eager
open _root_.Slots (FileSymbolContext)
namespace LinkReference.LocalValue
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

abbrev Row := Slice Locals.bald_layout_placement.Placement

def convert (ps : Slice Eager.Cell) : Row :=
  .from (ps.val.map localCell) (by simp)

private def packed (ps : _root_.Slots.bald_layout_placement.Placements) : Locals.bald_layout_placement.Placements :=
  ⟨.from (ps.slots.val.map fun p => ⟨p.out_sec,p.low⟩) (by simp),ps.wide⟩

private theorem packed_rows (ps : Slice Eager.Cell) :
    packed (_root_.Slots.bald_layout_placement.Placements.pack ps) =
      Locals.bald_layout_placement.Placements.pack (convert ps) := by
  simp only [packed, _root_.Slots.bald_layout_placement.Placements.pack, Locals.bald_layout_placement.Placements.pack,
    LinkReference.CompactPlacement.wide, convert, Slice.from_val, List.map_map, List.any_map]
  rfl

def directory (c : FileSymbolContext) : Slice Locals.bald_layout_placement.Placements :=
  let ps := c.layout.sections.placements.slice
  .from (ps.val.map packed) (by simp)

def shared (c : FileSymbolContext) (j : Job) (idx : Nat) (bytes : ByteArray) (f : FileInfo) : Input :=
  let t := { fileLayout j (layout j) idx f with placements := directory c }
  ⟨t,Slots.index (fileId j idx),source bytes f⟩

variable {r : Request} {j : Job} {ps : List NamePart} {fs : Slice InputFile}
    {addr : NameAddress} {res : NativeTable} {seed : InputFile} {c : FileSymbolContext}
    {choose : SelectorFn} {b : Slots.Base} {idx : Nat} {bytes : ByteArray} {f : FileInfo}

theorem project (j : Job) (idx : Nat) (seed : InputFile) (bytes : ByteArray) (f : FileInfo) :
    convert (inner (Native.mapFor j (layout j)) idx (projectFile seed bytes f)) =
      tabulate f (fileCell j (layout j) idx) := by
  apply Slice.ext
  simp [convert,inner,projectFile,headers,tabulate,sectionCount,fileCell,Function.comp_def]

theorem in_directory (h : Tables b (forFiles j fs) fs res ps choose r j (layout j) addr c)
    (pos : (files j)[(fileId j idx).val]? = some idx)
    (obj : fs.val[(fileId j idx).val]? = some (projectFile seed bytes f)) :
    (directory c).val[(Slots.index (fileId j idx)).val]? =
      some (Locals.bald_layout_placement.Placements.pack (tabulate f (fileCell j (layout j) idx))) := by
  have hit := h.placements _ (List.getElem?_eq_some_iff.mp obj).choose
  rw [forFiles] at hit
  simp only [pos,obj] at hit
  simp only [directory,Slice.from_val,List.getElem?_map]
  change c.layout.sections.placements.val[(Slots.index (fileId j idx)).val]?.map packed = _
  simp [Slots.index,hit,packed_rows,project]

theorem same_slot (c : FileSymbolContext) (j : Job) (idx : Nat) (bytes : ByteArray) (f : FileInfo) :
    (shared c j idx bytes f).pos.val = (fileId j idx).val ∧
    (shared c j idx bytes f).pos.val ≤ Std.U32.rMax := by
  have small : (fileId j idx).val < 2^32 := (fileId j idx).bv.isLt
  simp [shared,Slots.index,Std.U32.rMax]
  omega

end LinkReference.LocalValue
