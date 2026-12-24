import MachoFat

/-! A universal file with two slices for one CPU type. The second one's subtype has a flag. -/
open Aeneas Aeneas.Std Result
open bald_macho_fat
namespace MachoFatCases

def file : List Std.U8 := [0xca#u8,0xfe#u8,0xba#u8,0xbe#u8,0#u8,0#u8,0#u8,2#u8,
  0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,5#u8,0#u8,0#u8,0#u8,48#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,0#u8,
  0#u8,0#u8,0#u8,1#u8,0x80#u8,0#u8,0#u8,2#u8,0#u8,0#u8,0#u8,49#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,0#u8,7#u8,8#u8]

/-- Where the chosen slice starts. -/
def chosen (subtype : Std.I32) : Option Nat :=
  match (choose (.from file (by simp [file]; scalar_tac)) .Fat32 2#usize ⟨1#i32,subtype⟩).match with
  | .ok (.Ok r) => r.map (·.1.val)
  | _ => none

def FatSubtype := chosen 2#i32
def FatFirst := chosen 9#i32

end MachoFatCases
