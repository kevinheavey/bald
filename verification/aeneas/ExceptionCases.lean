import PeImageMetadata

/-! Two rows of ARM64 out of order, with and without room after them. -/
open Aeneas Aeneas.Std Result bald_pe_image_metadata
namespace ExceptionCases
instance : Foreign Unit := ⟨Unit,fun _ s _ _ => ok s⟩

def file : Slice Std.U8 :=
  (Array.make 28#usize [7#u8,7#u8,7#u8,7#u8,0#u8,32#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8,5#u8,0#u8,0#u8,0#u8,
    9#u8,9#u8,9#u8,9#u8,9#u8,9#u8,9#u8,9#u8]).to_slice

def table (reserve : Std.U64 × Std.U64) (size : Std.U64) : exceptions.Table :=
  { rva := 0x3000#u64, file_off := 4#u64, size, reserve, arm64 := true, i386 := false }

/-- The directory and the file after it. -/
def said (t : exceptions.Table) (mingw : Bool) : Option (List Nat × List Nat) :=
  match (exceptions.write .alone file t mingw none).match with
  | .ok (.Ok d,out) => some (d.val.map (·.val),out.val.map (·.val))
  | _ => none

def RowOrder := said (table (0#u64,0#u64) 16#u64) true

def RowReserve := said (table (16#u64,8#u64) 24#u64) true

def RowExtent := said (table (16#u64,8#u64) 24#u64) false

end ExceptionCases
