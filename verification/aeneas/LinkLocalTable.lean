import LinkLocalRead
import LinkBatchLookup

/-! Reconstruct the local inputs from the ELF symbol table and the
reference layout. Each contribution has its own output section. The
file under consideration occupies position zero in the temporary view. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open Locals Locals.bald_input_types Locals.bald_layout_placement
open Locals.bald_layout_merge_types
open LinkPlan LinkObjects LinkResolve LinkLayout Relr.Elf Relr.Elf.Objects
namespace LinkReference.LocalValue
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private structure Unused where
  object : ObjectFile
  layout : LocalLayout
  output : OutputSection

private def empty : Unused := by
  repeat' first | exact none | exact default | exact ⟨0⟩ | exact Nat.zero_le _ | constructor!

private def read (b : ByteArray) (f : FileInfo) (i : Nat) : bald_elf_abi.Sym :=
  match (Binding.rowAt b f i).match with
  | .ok (some (s,_)) => symbol s
  | _ => ⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩

def source (b : ByteArray) (f : FileInfo) : ObjectFile :=
  { empty.object with
    elf32 := false
    symbols := .from ((List.range (Batch.count f)).map (read b f)) (by simp [Batch.count]) }

private def count (f : FileInfo) := min 0xff00 f.sections.size

private def tabulate {α} (f : FileInfo) (g : Nat → α) : Slice α :=
  .from ((List.range (count f)).map g) (by
    simp only [List.length_map,List.length_range]
    exact Nat.le_trans (Nat.min_le_left ..) (by scalar_tac))

private def placement (i : Nat) : Placement := ⟨~~~ (scalar i : Std.U32),0#u64⟩

private def output (l : Layout) (idx i : Nat) : OutputSection :=
  { empty.output with addr := scalar (atId l (idx * 65536 + i)).address }

def layoutFor (l : Layout) (idx : Nat) (f : FileInfo) : LocalLayout :=
  { empty.layout with
    placements := ⟨1,.cons (tabulate f placement) .nil,by scalar_tac⟩
    outsecs := tabulate f (output l idx) }

variable {idx i : Nat} {f : FileInfo} {b : ByteArray} {l : Layout}

theorem loaded {s : Binding.Sym} {key : Binding.Bytes}
    (readAt : Binding.Reads b f i s key) (valid : i < Batch.count f) :
    (source b f).symbols.val[i]? = some (symbol s) := by
  simp [source, valid, read, readAt.rowAt_ok]

private theorem atPos {α} (g : Nat → α) (valid : i < count f) :
    (tabulate f g).val[i]? = some (g i) := by
  simp [tabulate, valid]

theorem placed (inside : i < f.sections.size) (lim : f.sections.size < 0xff00)
    (small : (atId l (idx*65536 + i)).address < 2^64) :
    Placed (layoutFor l idx f) 0#usize i (atId l (idx*65536 + i)).address := by
  have valid : i < count f := Nat.lt_min.mpr ⟨Nat.lt_trans inside lim,inside⟩
  have fits : (scalar i : Std.U32).val = i :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by change i < 2^32; omega))
  refine ⟨tabulate f placement,placement i,output l idx i,rfl,atPos placement valid,?_,?_,?_⟩
  · change 2 < (~~~ (BitVec.ofNat 32 i)).toNat
    change (BitVec.ofNat 32 i).toNat = i at fits
    rw [BitVec.toNat_not, fits]
    omega
  · change (tabulate f (output l idx)).val[(~~~ (~~~ (BitVec.ofNat 32 i))).toNat]? = _
    change (BitVec.ofNat 32 i).toNat = i at fits
    rw [BitVec.not_not, fits, atPos _ valid]
  · simp [output,placement,Batch.scalar64 small]

end LinkReference.LocalValue
