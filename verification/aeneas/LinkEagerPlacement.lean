import GlobalSlot.Funs
import LinkBatchLookup
import LinkNativeSections

/-! Address lookup and the discard check both start at a physical
input section. For the latter an absent contribution must leave the
DROPPED sentinel, even if some retained piece has offset zero. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkObjects LinkPlan
namespace LinkReference.Eager
set_option maxHeartbeats 2600000

abbrev Cell := _root_.Slots.bald_layout_placement.Placement

def cell (t : Native.SectionMap) (idx i : Nat) : Cell :=
  match t.entries.find? (fun e => e.id == i + LinkIndex.stride * idx) with
  | some e => ⟨Native.encode e.output,scalar e.offset⟩
  | none => ⟨0#u32,0#u64⟩

def retained (j : Job) (idx i : Nat) :=
  j.parts.any (fun p => p.block.id == i + LinkIndex.stride * idx)

def Packed (s : LinkReference.Slot) (p : Cell) :=
  2 < p.out_sec.val ∧ (~~~ p.out_sec).val = s.index ∧
    s.output.placed.addr + p.offset.val = s.piece.addr

variable {r : Request} {j : Job} {out : ByteArray} {idx i : Nat}

theorem cell_kept (ready : prepare r = .ok j) (image : Implements j (layout j) out)
    {s : LinkReference.Slot} (hit : s ∈ slots j) (id : s.part.block.id = i + LinkIndex.stride * idx) :
    Packed s (cell (Native.mapFor j (layout j)) idx i) := by
  have valid := Native.valid ready image
  have found := Native.packed ready image hit
  obtain ⟨_,read,_⟩ := valid.2 _ (List.mem_of_find?_eq_some found)
  have bound : s.index < (Native.mapFor j (layout j)).bases.length :=
    (List.getElem?_eq_some_iff.mp read).choose
  have limit := valid.1
  have fit : s.output.placed.stop < 2^64 :=
    (Native.eligible (supported ready) (List.mem_of_getElem? (slot_section hit).1)).fits
  obtain ⟨lo,hi,_⟩ := slot_bounds hit
  unfold Packing.Piece.stop at hi
  have off : s.piece.addr - s.output.placed.addr < 2^64 := by omega
  obtain ⟨ordinary,decode⟩ := Native.encode_ok (show s.index < 0xfffffffd by omega)
  rw [cell,← id,found]
  refine ⟨ordinary,decode,?_⟩
  change _ + (scalar (s.piece.addr - s.output.placed.addr) : Std.U64).val = _
  rw [Batch.scalar64 off,Nat.add_sub_of_le lo]

theorem cell_dropped (ready : prepare r = .ok j) (gone : retained j idx i = false) :
    cell (Native.mapFor j (layout j)) idx i = ⟨0#u32,0#u64⟩ := by
  have entries : (Native.mapFor j (layout j)).entries = (slots j).map Native.reference := by
    simp only [Native.mapFor,ite_true,Native.built (supported ready)]; rfl
  rw [cell,entries]
  cases found : ((slots j).map Native.reference).find?
      (fun e => e.id == i + LinkIndex.stride * idx) with
  | none => rfl
  | some e =>
    obtain ⟨s,hit,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    have id : s.part.block.id = i + LinkIndex.stride * idx :=
      by
        have matchesId := List.find?_some found
        exact eq_of_beq matchesId
    have yes : retained j idx i = true := List.any_eq_true.mpr
      ⟨s.part,slot_part hit,by simp [id]⟩
    exact Bool.noConfusion (gone.symm.trans yes)

theorem cell_flag (ready : prepare r = .ok j) (image : Implements j (layout j) out)
    (idx i : Nat) :
    decide ((cell (Native.mapFor j (layout j)) idx i).out_sec = 0#u32) =
      !(retained j idx i) := by
  cases h : retained j idx i with
  | false => rw [cell_dropped ready h]; rfl
  | true =>
    obtain ⟨p,mem,id⟩ := List.any_eq_true.mp h
    obtain ⟨s,hit,rfl⟩ := slot_for mem
    have live := (cell_kept ready image hit (show s.part.block.id = i + LinkIndex.stride * idx
      from eq_of_beq id)).1
    have nz : (cell (Native.mapFor j (layout j)) idx i).out_sec ≠ 0#u32 := by
      intro eq
      rw [eq] at live
      exact (by decide : ¬ 2 < (0#u32).val) live
    simp [nz]

end LinkReference.Eager
