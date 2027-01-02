import GlobalSlot.Funs
import GlobalFast.Funs
import LocalValue.Funs

/-! Connect the file placement tables in all three Rust translations to
their logical rows. Only the reserved low word selects a wide offset.
The same input index must select the slot and the wide entry. -/
open Aeneas Aeneas.Std Result
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace LinkReference.CompactPlacement

def low (x : Std.U64) : Std.U32 :=
  if x.val < 0xffffffff then UScalar.cast .U32 x else core.num.U32.MAX

theorem narrow {x : Std.U64} (h : x.val < 0xffffffff) :
    low x ≠ core.num.U32.MAX ∧ core.convert.num.FromU64U32.from (low x) = x := by
  simp only [low, ite_eq_left h]
  constructor
  · intro eq
    have := congrArg UScalar.val eq
    simp [core.num.U32.MAX,Std.U32.rMax] at this
    scalar_tac
  · apply UScalar.eq_of_val_eq
    change (UScalar.cast .U64 (UScalar.cast .U32 x)).val = x.val
    simp
    scalar_tac

def wide {α} (rows : Slice α) (offset : α → Std.U64) : alloc.vec.Vec Std.U64 :=
  if rows.val.any (fun x => decide (0xffffffff ≤ (offset x).val)) then
    .from (rows.val.map offset) (by simp)
  else .from [] (by simp)

theorem read_wide {α} {rows : Slice α} {i : Std.Usize} {x : α} {offset : α → Std.U64}
    (hit : rows.val[i.val]? = some x) (h : ¬ (offset x).val < 0xffffffff) :
    alloc.vec.Vec.index_usize (wide rows offset) i = ok (offset x) := by
  have found : rows.val.any (fun y => decide (0xffffffff ≤ (offset y).val)) := by
    exact List.any_eq_true.mpr ⟨x,List.mem_of_getElem? hit,decide_eq_true (Nat.le_of_not_gt h)⟩
  simp [wide, found, alloc.vec.Vec.index_usize, hit]

end LinkReference.CompactPlacement

namespace Locals.bald_layout_placement
open LinkReference.CompactPlacement

def Placements.pack (rows : Slice Placement) : Placements :=
  ⟨.from (rows.val.map fun p => ⟨p.out_sec,low p.offset⟩) (by simp),LinkReference.CompactPlacement.wide rows Placement.offset⟩

@[simp] theorem Placements.get_pack (rows : Slice Placement) (i : Std.Usize) :
    Placements.impl.get (Placements.pack rows) i = ok rows.val[i.val]? := by
  simp only [Placements.impl.get, Placements.pack, core.slice.Slice.get]
  cases hit : rows.val[i.val]? with
  | none => simp [hit, core.option.Option.map]
  | some p =>
    simp [hit, core.option.Option.map,
      Placements.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared1CompactPlacement.call_once, Placements.impl.unpack,
      WideOffsets.impl.unpack]
    by_cases h : p.offset.val < 0xffffffff
    · simp [(narrow h).1,(narrow h).2]
    · have read := read_wide (offset := Placement.offset) hit h
      simp [low,h,read]

end Locals.bald_layout_placement

namespace Globals.bald_layout_placement
open LinkReference.CompactPlacement

def Placements.pack (rows : Slice Placement) : Placements :=
  ⟨.from (rows.val.map fun p => ⟨p.out_sec,low p.offset⟩) (by simp),LinkReference.CompactPlacement.wide rows Placement.offset⟩

@[simp] theorem Placements.get_pack (rows : Slice Placement) (i : Std.Usize) :
    Placements.impl.get (Placements.pack rows) i = ok rows.val[i.val]? := by
  simp only [Placements.impl.get, Placements.pack, core.slice.Slice.get]
  cases hit : rows.val[i.val]? with
  | none => simp [hit, core.option.Option.map]
  | some p =>
    simp [hit, core.option.Option.map,
      Placements.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared1CompactPlacement.call_once, Placements.impl.unpack,
      WideOffsets.impl.unpack]
    by_cases h : p.offset.val < 0xffffffff
    · simp [(narrow h).1,(narrow h).2]
    · have read := read_wide (offset := Placement.offset) hit h
      simp [low,h,read]

end Globals.bald_layout_placement

namespace Slots.bald_layout_placement
open LinkReference.CompactPlacement

def Placements.pack (rows : Slice Placement) : Placements :=
  ⟨.from (rows.val.map fun p => ⟨p.out_sec,low p.offset⟩) (by simp),LinkReference.CompactPlacement.wide rows Placement.offset⟩

@[simp] theorem Placements.get_pack (rows : Slice Placement) (i : Std.Usize) :
    Placements.impl.get (Placements.pack rows) i = ok rows.val[i.val]? := by
  simp only [Placements.impl.get, Placements.pack, core.slice.Slice.get]
  cases hit : rows.val[i.val]? with
  | none => simp [hit, core.option.Option.map]
  | some p =>
    simp [hit, core.option.Option.map,
      Placements.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared1CompactPlacement.call_once, Placements.impl.unpack,
      WideOffsets.impl.unpack]
    by_cases h : p.offset.val < 0xffffffff
    · simp [(narrow h).1,(narrow h).2]
    · have read := read_wide (offset := Placement.offset) hit h
      simp [low,h,read]

end Slots.bald_layout_placement
