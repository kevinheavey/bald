import LinkEagerPlacement
import LinkEagerContext

/-! The outer vector follows extraction order. Each inner vector
uses the physical section count of the corresponding file, including
section zero, non-allocated sections and discarded contributions. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkResolve LinkPlan
open Relr.Elf Relr.Elf.Objects
namespace LinkReference.Defining

theorem section_count {bytes : ByteArray} {f : FileInfo} (read : readInfoAs 8 1 bytes = .ok f) :
    (headers bytes f).val.length = f.sections.size ∧ f.sections.size < 2^32 := by
  have limit := (tables read).2.1
  exact ⟨by simp [headers,Nat.min_eq_right (show f.sections.size ≤ 0xffffffff by omega)],limit⟩

end LinkReference.Defining

open LinkReference.Batch LinkReference.Defining
open _root_.Slots
namespace LinkReference.Eager
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

def inner (t : Native.SectionMap) (idx : Nat) (obj : InputFile) : Slice Cell :=
  .from ((List.range obj.sections.val.length).map (cell t idx)) (by simp)

def forFiles (j : Job) (fs : Slice InputFile) : Placements :=
  let t := Native.mapFor j (layout j)
  fun pos =>
    match (files j)[pos]?, fs.val[pos]? with
    | some idx, some obj => inner t idx obj
    | _, _ => .from [] (by simp)

structure Projected (j : Job) (idx i : Nat) (p : Cell) : Prop where
  flag : decide (p.out_sec = 0#u32) = !(retained j idx i)
  dropped : retained j idx i = false → p = ⟨0#u32,0#u64⟩
  live : ∀ s ∈ slots j, s.part.block.id = i + LinkIndex.stride * idx → Packed s p

structure Directory (r : Request) (j : Job) (c : FileSymbolContext) : Prop where
  entry : ∀ (pos idx : Nat) bytes f ms, (files j)[pos]? = some idx → r.members = .ok ms →
    (r.regular ++ ms)[idx]? = some bytes → readInfoAs 8 1 bytes = .ok f →
    ∃ row, c.layout.sections.placements.val[pos]? = some (_root_.Slots.bald_layout_placement.Placements.pack row) ∧ row.val.length = f.sections.size ∧
      ∀ i, i < f.sections.size → ∃ p, row.val[i]? = some p ∧ Projected j idx i p

variable {r : Request} {j : Job} {out : ByteArray} {fs : Slice InputFile} {seed : InputFile}
    {addr : NameAddress} {ps : List NamePart} {res : NativeTable}
    {choose : SelectorFn} {b : Slots.Base} {c : FileSymbolContext}

theorem Tables.directory (h : Tables b (forFiles j fs) fs res ps choose r j (layout j) addr c)
    (ready : prepare r = .ok j) (image : Implements j (layout j) out)
    (loaded : Loaded seed r j fs) : Directory r j c := by
  constructor
  intro pos idx bytes f ms num archive file read
  have obj := loaded.entry pos idx bytes f ms num archive file read
  have entry := h.placements pos (List.getElem?_eq_some_iff.mp obj).choose
  have size : (projectFile seed bytes f).sections.val.length = f.sections.size :=
    (section_count read).1
  let t := Native.mapFor j (layout j)
  refine ⟨inner t idx (projectFile seed bytes f),?_,?_,?_⟩
  · simpa only [forFiles,num,obj] using entry
  · simp [inner,size]
  intro i inside
  exact ⟨cell t idx i,by simp [inner,size,inside],cell_flag ready image idx i,
    cell_dropped ready,fun _ hit id => cell_kept ready image hit id⟩

end LinkReference.Eager
