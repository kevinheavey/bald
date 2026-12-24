import PlacedRows

/-! The parallel binner turns the class table of a file into its placements. Each slot gets the row of its class. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_serial
open bald_layout_bin_serial.bald_layout_bin_chunks (PackedClass SecClass FileMergeId)
open bald_layout_merge_types (OutputSectionId MergeMapId)
open bald_layout_placement (Placement)
namespace PlacedClasses
variable {M : Type} {merges : core.ops.function.Fn M FileMergeId MergeMapId}

/-- The row for a class. A normal section lies `rel` bytes past the start of its run. -/
def RowOf (merges : core.ops.function.Fn M FileMergeId MergeMapId) (merge : M) (starts : Slice (OutputSectionId × Std.U64)) (row : Placement) : SecClass → Prop
  | .Normal chunk rel => ∃ i start, starts.val[chunk.val]? = some (i,start) ∧ row.out_sec.val + i.val = 2^32 - 1 ∧ row.offset.val = start.val + rel.val
  | .Merge id => ∃ n, merges.call merge id = ok n ∧ Placement.merge n = ok row
  | .EhFrame => row = ⟨bald_layout_placement.EH_FRAME_SEC,0#u64⟩
  | _ => row = ⟨bald_layout_placement.DROPPED,0#u64⟩

/-- What packing guarantees: the run of a section got a place, with room for the section, and each merged section has a number. -/
def Fit (merges : core.ops.function.Fn M FileMergeId MergeMapId) (merge : M) (starts : Slice (OutputSectionId × Std.U64)) : SecClass → Prop
  | .Normal chunk rel => ∃ i start, starts.val[chunk.val]? = some (i,start) ∧ start.val + rel.val < 2^64
  | .Merge id => ∃ n row, merges.call merge id = ok n ∧ Placement.merge n = ok row
  | _ => True

/-- The placement whose 12 bytes are those of a class. -/
def read (c : PackedClass) : Placement := ⟨c.code,⟨c.high.bv ++ c.low.bv⟩⟩

theorem packs (p : Placement) : ∃ c, runs.packed p = ok c ∧ read c = p := by
  refine ⟨_,rfl,?_⟩
  have same (x : BitVec 64) : (x >>> 32).setWidth 32 ++ x.setWidth 32 = x := by
    apply BitVec.eq_of_toNat_eq
    have := x.isLt
    rw [BitVec.toNat_append,BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
      ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide)),Nat.shiftLeft_eq]
    omega
  unfold read
  rw [same]

/-- **The slot of a section gets the row of its class.** -/
theorem class_placed {merge : M} {starts : Slice (OutputSectionId × Std.U64)} {old : PackedClass} {c : SecClass} (is : old.get = ok c)
    (ready : Fit merges merge starts c) : ∃ new, runs.place_class merges old starts merge = ok new ∧ RowOf merges merge starts (read new) c := by
  cases c with
  | Normal chunk rel =>
    obtain ⟨i,start,run,room⟩ := ready
    obtain ⟨p,made,target,offset⟩ := PlacedRows.placed_exact starts (UScalar.cast .Usize chunk) rel (by simpa using run) room
    obtain ⟨new,packed,back⟩ := packs p
    refine ⟨new,?_,i,start,run,back ▸ target,back ▸ offset⟩
    simp only [runs.place_class,is,bald_layout_bin_serial.bald_layout_bin_chunks.ChunkId.index,made,packed,bind_ok]
  | Merge id =>
    obtain ⟨n,row,number,made⟩ := ready
    obtain ⟨new,packed,back⟩ := packs row
    refine ⟨new,?_,n,number,back ▸ made⟩
    simp only [runs.place_class,is,number,made,packed,bind_ok]
  | _ =>
    obtain ⟨new,packed,back⟩ := packs ⟨_,0#u64⟩
    refine ⟨new,?_,back⟩
    simp only [runs.place_class,is,packed,bind_ok]

#print axioms class_placed
end PlacedClasses
