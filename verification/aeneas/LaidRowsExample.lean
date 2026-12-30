import LaidRows
import LaidOutExample

/-! `LaidRows` on the two inputs of `LaidOutExample`, which change places: the binners stored 5 bytes at 0 and 3 bytes at 8, and the sort puts the 3 bytes first. -/
open Aeneas Aeneas.Std Result
namespace LaidRowsExample
open bald_layout_bin_order
open LaidOutExample (World files whole table output inputs known gives early later)
open StoredRows (Table offset)
open LayoutContents (Row Stands)

def text : Slice Std.U8 := .from (OutputLookup.word ".init_array") (by simp [OutputLookup.word]; scalar_tac)
def three : StoreInput.Item := ⟨text,3#u64,3#u64,14#u32,14#u32,0#u64,8#u64,3#u64,(0,1),⟨3,by decide⟩⟩
def five : StoreInput.Item := ⟨text,3#u64,3#u64,14#u32,14#u32,0#u64,4#u64,5#u64,(0,0),⟨2,by decide⟩⟩

/-- The new order. Each piece has the offset that Bald's table has afterwards. -/
def mine (new : Table) : List Row := [
  ((three,7,8),{(default : SystemLink.Stages.Piece) with offset := ((offset new later).map (·.val)).getD 0}),
  ((five,7,0),{(default : SystemLink.Stages.Piece) with offset := ((offset new early).map (·.val)).getD 0})]
def num (m : Row) : StoredOffsets.Id := if m.1.1.room = 3#u64 then later else early

/-- **`lay_out` leaves the section packed**: the 3 bytes at 0, and the 5 bytes at 4. -/
theorem example_stands : ∃ new out, lay_out (σ := World) files whole table output inputs = ok (.Ok (),new,out) ∧ Stands 0 out.size.val (mine new) ∧
    (mine new).map (·.2.offset) = [0,4] ∧ out.size.val = 9 := by
  obtain ⟨new,out,run,placed⟩ := LaidOutExample.example_laid
  have nums : (mine new).map num = [later,early] := by simp [mine,num,three,five]
  have S := LaidRows.stands (mine := mine new) (num := num) (d := 0) (by rw [nums]; exact placed) (fun m mm => ?_) fun m mm o at_ => ?_
  · refine ⟨new,out,run,S,?_⟩
    obtain ⟨offsets,packs,is⟩ := S
    have value : RunPacking.pack 0 ((mine new).map (·.1.1.item)) = ([0,4],9) := by show RunPacking.pack 0 [⟨8,3⟩,⟨4,5⟩] = _; decide +kernel
    rw [value] at packs
    obtain ⟨rfl,size⟩ := Prod.mk.inj packs
    exact ⟨by rw [is]; rfl,size⟩
  · have := gives (num m) (by rw [← nums]; exact List.mem_map_of_mem mm)
    refine this.trans ?_
    rcases List.mem_cons.mp mm with rfl | mm
    · simp [LaidOutExample.g,num,three,later]
    · cases List.mem_singleton.mp mm; simp [LaidOutExample.g,num,five,early]
  · rcases List.mem_cons.mp mm with rfl | mm
    · have at_ : offset new later = some o := by simpa [num,three] using at_
      simp [at_]
    · cases List.mem_singleton.mp mm
      have at_ : offset new early = some o := by simpa [num,five] using at_
      simp [at_]

#print axioms example_stands
end LaidRowsExample
