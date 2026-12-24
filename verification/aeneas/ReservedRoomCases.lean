import ElfReplaceFirst

/-! A table of 16 bytes at 0x1000 in memory and in the file, with room for 32. -/
open Aeneas Aeneas.Std Result bald_elf_replace_first
namespace ReservedRoomCases

def load (filesz memsz : Std.U64) : bald_elf_replace_elf.Segment := ⟨1#u32,4#u32,0#u64,0#u64,filesz,memsz,4096#u64⟩
def sec (kind : Std.U32) (flags addr offset size : Std.U64) : bald_elf_replace_elf.Section :=
  ⟨0#u32,kind,flags,addr,offset,size,0#u32,0#u32,1#u64,0#u64⟩

def kept (s : bald_elf_replace_elf.Segment) (o : bald_elf_replace_elf.Section) : Option Bool :=
  match (checked_room (.from [s] (by simp; scalar_tac)) (.from [sec 1#u32 2#u64 4096#u64 4096#u64 16#u64,o] (by simp; scalar_tac))
    0#usize 32#u64 8192#u64).match with
  | .ok r => some r.isSome
  | _ => none

/-- The section before the table ends where it starts. -/
def RoomTouching := kept (load 8192#u64 8192#u64) (sec 1#u32 2#u64 4080#u64 4080#u64 16#u64)
/-- A section that is not loaded has file bytes in the room. -/
def RoomFileAlias := kept (load 8192#u64 8192#u64) (sec 1#u32 0#u64 0#u64 4120#u64 4#u64)
/-- The file part of the LOAD ends inside the room. -/
def RoomFilePart := kept (load 4120#u64 8192#u64) (sec 0#u32 0#u64 0#u64 0#u64 0#u64)

/-- The first free place after a segment from 0x1000 to 0x1500. -/
def FirstAbove : Option Nat :=
  match (At.past (.from [⟨1#u32,4#u32,0#u64,4096#u64,1280#u64,1280#u64,4096#u64⟩] (by simp; scalar_tac)) 100#u64).match with
  | .ok (some (at_,_)) => some at_.1.val
  | _ => none

/-- Where in the file the next area starts after one of 16 bytes. -/
def FirstNext : Option Nat :=
  match (At.take (4096#u64,4096#u64) 16#u64 16#u64).match with
  | .ok (_,next) => some next.2.val
  | _ => none

end ReservedRoomCases
