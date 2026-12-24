import DsoTables

/-! Tables of versions with a few entries. -/
open Aeneas Aeneas.Std Result bald_dso_tables
namespace DsoTablesCases

def value {α : Type} (r : Result α) : Option α := match r.match with | .ok a => some a | _ => none

/-- Two versions with a gap before each. A later entry replaces an earlier one. -/
def Stored : Option (List (Option Nat)) := value do
  let a ← put_version core.marker.CopyU32 (.from [] (by simp)) 1#u16 7#u32
  let b ← put_version core.marker.CopyU32 a 3#u16 8#u32
  let c ← put_version core.marker.CopyU32 b 1#u16 9#u32
  ok (c.val.map (·.map UScalar.val))

instance : Foreign Unit where

/-- Sizes are 1, and a cast gives no records. Nothing else returns. -/
instance : Calls Unit := by
  constructor <;> intros <;>
    first
    | exact ok 1#usize
    | exact ok (.Ok (Slice.from [] (by simp)))
    | exact fail .undef

/-- What a reader makes of its result: `none` for a panic, and `some none` for an error. -/
def outcome {α : Type} (r : Result (core.result.Result α anyhow.Error)) (n : α → Nat) : Option (Option Nat) :=
  (value r).map fun | .Ok a => some (n a) | .Err _ => none

/-- Four bytes with a string table of three and other sections of this kind. -/
def file : Slice Std.U8 := (Array.make 4#usize [0#u8,65#u8,0#u8,7#u8]).to_slice

def section_ (kind : Std.U32) (size : Std.U64) (link info : Std.U32) : bald_elf_abi.Shdr :=
  ⟨0#u32,kind,0#u64,0#u64,0#u64,size,link,info,0#u64,2#u64⟩

def sections (kind : Std.U32) (size : Std.U64) (link info : Std.U32) : Slice bald_elf_abi.Shdr :=
  (Array.make 2#usize [section_ 3#u32 3#u64 0#u32 0#u32,section_ kind size link info]).to_slice

/-- The bytes of the table that is linked, and an error for another section. -/
def Linked := [0#u32,1#u32].map fun link =>
  outcome (linked_strtab (σ := Unit) file (sections 6#u32 0#u64 0#u32 0#u32) (section_ 6#u32 0#u64 link 0#u32) (toStr "a",toStr "b",toStr "c"))
    (·.val.length)

/-- A cast of bytes to the end of the file, and one too many. -/
def Bytes := [4#usize,5#usize].map fun n => outcome (cast_slice (σ := Unit) U8.Insts.BytemuckPodPod file 0#u64 n (toStr "x")) (·.val.length)

/-- An empty section of definitions, with a link to its strings and with one to no section. -/
def Defined := [0#u32,9#u32].map fun link =>
  outcome (parse_verdef (σ := Unit) (toStr "a") file (sections 0x6ffffffd#u32 0#u64 link (if link = 0#u32 then 9#u32 else 0#u32))) (·.val.length)

/-- Entries of whole and of half symbols. -/
def Entries := [2#u64,3#u64].map fun size =>
  outcome (parse_versym (σ := Unit) (toStr "a") file (sections 0x6fffffff#u32 size 0#u32 0#u32)) fun o => o.elim 0 fun t => t.val.length+1

end DsoTablesCases
