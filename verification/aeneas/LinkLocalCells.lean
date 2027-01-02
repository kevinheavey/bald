import LinkLocalTable
import LinkLocalCases
import LinkEagerPlacement

/-! A local sees the same packed row as a global defined in this
input. Keep the observed placement interface for foreign layouts. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open Locals Locals.bald_layout_placement Locals.bald_layout_merge_types
open LinkObjects LinkPlan Relr.Elf.Objects
namespace LinkReference.LocalValue
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def localCell (p : Eager.Cell) : Locals.bald_layout_placement.Placement := ⟨p.out_sec,p.offset⟩

def fileCell (j : Job) (l : Layout) (idx i : Nat) : Locals.bald_layout_placement.Placement :=
  let t := Native.mapFor j l
  if l = layout j then localCell (Eager.cell t idx i) else placement t l idx i

def fileLayout (j : Job) (l : Layout) (idx : Nat) (f : FileInfo) : LocalLayout :=
  { layoutFor (Native.mapFor j l) l idx f with
    placements := ⟨1,.cons (Locals.bald_layout_placement.Placements.pack (tabulate f (fileCell j l idx))) .nil,by scalar_tac⟩ }

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray}
    {idx i : Nat} {f : FileInfo}

theorem active_cell (ready : prepare r = .ok j) (image : Implements j l out)
    (kept : Eager.retained j idx i) :
    fileCell j l idx i = placement (Native.mapFor j l) l idx i := by
  by_cases eq : l = layout j
  · subst l
    obtain ⟨p,mem,id⟩ := List.any_eq_true.mp kept
    obtain ⟨s,hit,rfl⟩ := slot_for mem
    have same : s.part.block.id = i + LinkIndex.stride * idx := eq_of_beq id
    simp only [fileCell,ite_true,Eager.cell,placement,Native.SectionMap.entry,
      ← same,Native.packed ready image hit]
    rfl
  · rw [fileCell,ite_eq_right eq]

theorem active_placement (ready : prepare r = .ok j) (image : Implements j l out)
    (kept : Eager.retained j idx i) (inside : i < f.sections.size) (lim : f.sections.size < 2^32)
    (small : (atId l (i + LinkIndex.stride * idx)).address < 2^64) :
    Placed (fileLayout j l idx f) 0#usize i (atId l (i + LinkIndex.stride * idx)).address := by
  have valid : i < sectionCount f := by unfold sectionCount; omega
  obtain ⟨live,o,read,address⟩ := output_at (Native.valid ready image) idx i f
  have atCell := atPos (fileCell j l idx) valid
  rw [active_cell ready image kept] at atCell
  exact ⟨_,_,o,rfl,atCell,live,read,address small⟩

/-- Bounds for the visitor include every symbol in the prefix, even
those without a relocation or a live definition. -/
theorem ordinary_cell (ready : prepare r = .ok j) (image : Implements j l out)
    (idx i : Nat) (f : FileInfo) :
    Ordinary (fileLayout j l idx f) (fileCell j l idx i) := by
  have ordinary : Ordinary (fileLayout j l idx f) (placement (Native.mapFor j l) l idx i) := by
    obtain ⟨live,o,read,_⟩ := output_at (Native.valid ready image) idx i f
    exact .inr ⟨live,o,read⟩
  cases kept : Eager.retained j idx i with
  | true => rwa [active_cell ready image kept]
  | false =>
    by_cases eq : l = layout j
    · subst l
      rw [fileCell,ite_eq_left rfl,Eager.cell_dropped ready kept]
      exact .inl (by rw [DROPPED,PlacementTarget.impl.DROPPED]; rfl)
    · rw [fileCell,ite_eq_right eq]
      exact ordinary

end LinkReference.LocalValue
