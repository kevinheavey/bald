import HeaderSeal
import HeaderCases

/-! `checksum_alone`, `stamps_alone` and `flags_alone` for the small image in [the cases](HeaderCases.lean). `#guard` runs Bald's functions. -/
open Aeneas Aeneas.Std Result bald_pe_write_headers HeaderCases
open LinkBytes (bytes)
namespace SealExample

#guard SealSum == some [(60,8),(96,136)]
#guard SealStamp == some [(16,4),(17,3),(18,2),(19,1),(60,8),(104,4),(105,3),(106,2),(107,1)]

private theorem place : HeaderStore.num finished.val 0x3c 4 = 8 := by decide +kernel
private theorem long : finished.val.length = 128 := by decide +kernel

/-- The bytes on both sides of the checksum stay. -/
theorem sum_apart {out} (run : summed = ok out) : [60,95,100].map (fun i => (bytes out.val).data[i]?) = [some 8,some 0,some 0] := by
  have edited := HeaderSeal.checksum_alone run (by rw [place,long]; decide)
  rw [place] at edited
  have all : ∀ i ∈ [60,95,100], (bytes out.val).data[i]? = (bytes finished.val).data[i]? := fun i mem => edited.others i (by revert i; decide)
  rw [List.map_congr_left all]
  decide +kernel

/-- So do those around the timestamps of the header and of an entry of the debug directory at 100. -/
theorem stamps_apart {out} (run : stamped = ok out) : [15,20,60,103,108].map (fun i => (bytes out.val).data[i]?) = [some 0,some 0,some 8,some 0,some 0] := by
  have entries : (.from [100#usize] (by simp; scalar_tac) : Slice Std.Usize).val = [100#usize] := Slice.from_val ..
  have edited := HeaderSeal.stamps_alone run (by rw [place,long]; decide) (by
    intro e mem
    rw [entries] at mem
    obtain rfl := List.mem_singleton.mp mem
    rw [long]; simp)
  rw [place,entries] at edited
  have all : ∀ i ∈ [15,20,60,103,108], (bytes out.val).data[i]? = (bytes finished.val).data[i]? := fun i mem => edited.others i (by
    intro q own
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at own mem
    rcases own with rfl | rfl <;> simp <;> omega)
  rw [List.map_congr_left all]
  decide +kernel

#guard match (write_dependent_load_flags finished (some 1#usize) ⟨⟨0x201#u16,by decide⟩⟩ false).match with
  | .ok _ => true
  | _ => false

/-- The load configuration is at byte 1 here, so its flags are at 79. -/
theorem flags_apart {w out} (run : write_dependent_load_flags finished (some 1#usize) ⟨⟨0x201#u16,by decide⟩⟩ false = ok (w,out)) :
    [60,78,81].map (fun i => (bytes out.val).data[i]?) = [some 8,some 0,some 0] := by
  have edited := HeaderSeal.flags_alone run (by simp; scalar_tac)
  have all : ∀ i ∈ [60,78,81], (bytes out.val).data[i]? = (bytes finished.val).data[i]? := fun i mem => edited.others i (by revert i; decide)
  rw [List.map_congr_left all]
  decide +kernel

#print axioms sum_apart
#print axioms flags_apart
#print axioms stamps_apart
end SealExample
