import PeImageSectionLayout

/-! Observations of the addresses of output sections, with pages of 4096 bytes and 512 in the file. -/
open Aeneas Aeneas.Std Result bald_pe_image_section_layout
namespace AddressCases

def output (size align rva : Std.U64) : bald_pe_write_plan.OutSec :=
  { number := none, «name» := alloc.vec.Vec.new _, chars := 0#u32, align, size, rva, file_off := 0#u64, has_raw := true, initialized_size := none }

def places (r : Result (core.result.Result α anyhow.Error × Slice bald_pe_write_plan.OutSec)) : Option (List Nat) :=
  match r.match with
  | .ok (.Ok _,os) => some (os.val.map (·.rva.val))
  | _ => none

/-- Two sections in the other order. -/
def run (a b : bald_pe_write_plan.OutSec) : Option (List Nat) :=
  places (addresses.place_in_order (.from [a,b] (by simp; scalar_tac)) (.from [⟨1#u32⟩,⟨0#u32⟩] (by simp; scalar_tac)) ⟨4096#u64,512#u64⟩ ⟨4096#u64,512#u64,false⟩)

/-- The second starts at the next page. -/
def AddressPage := run (output 8#u64 1#u64 0#u64) (output 16#u64 1#u64 0#u64)
/-- An alignment past a page is kept. -/
def AddressLarge := run (output 8#u64 8192#u64 0#u64) (output 4097#u64 1#u64 0#u64)
/-- An empty section gets a multiple of its own alignment, and the one with contents stays. -/
def AddressEmpty := places (addresses.place_empty (.from [output 0#u64 8192#u64 0#u64,output 8#u64 1#u64 0#u64] (by simp; scalar_tac)) 4096#u64)

end AddressCases
