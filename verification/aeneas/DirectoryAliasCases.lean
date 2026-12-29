import PeDirectoryMerge

/-! An eight-byte section at offset 4 of a directory, and new offsets in one. -/
open Aeneas Aeneas.Std Result bald_pe_directory_merge
namespace DirectoryAliasCases

def section_ : bald_pe_write_plan.OutSec where
  number := none
  «name» := alloc.vec.Vec.new Std.U8
  chars := 0#u32
  align := 1#u64
  size := 8#u64
  rva := 0#u64
  file_off := 0#u64
  has_raw := true
  initialized_size := none

/-- Whether the alias has raw data, and how much, for a directory's raw size. -/
def alias_ (raw : Std.U64) : Option (Bool × Option Nat) :=
  match (place_alias section_ 0x1000#u64 0x400#u64 raw 4#u64).match with
  | .ok (_,s) => some (s.has_raw,s.initialized_size.map (·.val))
  | _ => none

def AliasCut := alias_ 64#u64
def AliasEnd := alias_ 4#u64

/-- One byte with data and two without, each at a multiple of 8, behind the 5 bytes of a section. -/
def ChunkPack := match (pack (.from [⟨0#u64,0#u64,8#u64,1#u64,true,none⟩,⟨8#u64,0#u64,8#u64,2#u64,false,none⟩] (by simp; scalar_tac)) 5#u64 1#u64).match with
  | .ok (r,s) => some (r.map fun (x : Std.U64 × Std.U64) => (x.1.val,x.2.val),s.val.map fun (c : Chunk) => c.new.val)
  | _ => none

end DirectoryAliasCases
