import EhFrameHdr

/-! Observations of a header with two rows. -/
open Aeneas Aeneas.Std Result bald_eh_frame_hdr
namespace FrameHeaderCases

def blank : Slice Std.U8 := .from (List.replicate 28 0#u8) (by have := Std.Usize.max_def; simp; scalar_tac)
def table : Slice (Std.U64 × Std.U64) := .from [(0x1000#u64,0x3010#u64),(0x1040#u64,0x3000#u64)] (by
  have := Std.Usize.max_def; simp; scalar_tac)

/-- The header at 0x2000 of records at 0x3000, or nothing if an offset is out of range. -/
def header (code : Std.U64) (big : Bool := false) : List Nat :=
  match (write false big .alone blank code 0x3000#u64 table 2#u32).match with
  | .ok (.Ok _,out) => out.val.map (·.val)
  | _ => []

def part (from_ n : Nat) := ((header 0x2000#u64).drop from_).take n
def FrameHeaderStart := part 4 4
def FrameHeaderCode := part 12 4
def FrameHeaderStep := part 20 8

end FrameHeaderCases
