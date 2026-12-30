import FrameHeaderReach

/-! The search table for one function at 0x1000, whose record is at 0x2018. `.eh_frame` is at 0x2000 and its table at 0x2040. -/
open Aeneas Aeneas.Std Result
open bald_eh_frame_hdr bald_par
namespace FrameHeaderExample
open FrameHeader

def out : Slice Std.U8 := .from (List.replicate 20 0#u8) (by simp; scalar_tac)
def table : Slice (Std.U64 × Std.U64) := .from [(0x1000#u64,0x2018#u64)] (by simp; scalar_tac)

theorem refers_example (par : Par) : ∃ r, write false false par out 0x2040#u64 0x2000#u64 table 1#u32 = ok (.Ok (),r) ∧ r.val.length = 20 ∧ LeFields.word r.val 0 = 0x3b031b01 ∧
    LeFields.word r.val 4 = 0xffffffbc ∧ LeFields.word r.val 8 = 1 ∧ LeFields.word r.val 12 = 0xffffefc0 ∧ LeFields.word r.val 16 = 0xffffffd8 := by
  obtain ⟨r,run,size,a,b,c,d⟩ := refers par out 0x2040#u64 0x2000#u64 table 1#u32 rfl rfl (by decide) 0xffffffbc (by decide +kernel) (fun _ => 0xffffefc0) (fun _ => 0xffffffd8) (by
    intro i lt
    obtain rfl : i = 0 := Nat.lt_one_iff.mp lt
    exact (by decide +kernel : LinkReference.Frames.relative 0x1000 0x2040 = .ok 0xffffefc0 ∧ LinkReference.Frames.relative 0x2018 0x2040 = .ok 0xffffffd8))
  exact ⟨r,run,size,a,b,c,d 0 (by decide)⟩

/-- Every address in the table that it wrote is in reach, and the claim's distance is defined. -/
theorem reached_example (par : Par) : ∃ r, write false false par out 0x2040#u64 0x2000#u64 table 1#u32 = ok (.Ok (),r) ∧ Near 0x1000#u64 0x2040#u64 ∧
    ∃ v, LinkReference.Frames.relative 0x1000 0x2040 = .ok v := by
  obtain ⟨r,run,_⟩ := refers_example par
  have near := ((FrameHeaderReach.reached rfl run).2 _ List.mem_cons_self).1
  exact ⟨r,run,near,FrameHeaderReach.near_fits near (by decide)⟩

#print axioms refers_example
#print axioms reached_example
end FrameHeaderExample
