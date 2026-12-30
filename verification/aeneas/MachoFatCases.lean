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

/-! A dylib out of a universal file. -/

def big (n : Nat) : List Nat := [n/16777216%256,n/65536%256,n/256%256,n%256]
def little (n : Nat) : List Nat := (big n).reverse
/-- The header of a dylib without commands. -/
def image (cpu sub : Nat) : List Nat := little 0xfeedfacf++little cpu++little sub++little 6++little 0++little 0++little 0++little 0
/-- An image for x86-64, one for arm64e, one for arm64, and more. -/
def two : List Std.U8 := (big 0xcafebabe++big 3++big 0x01000007++big 3++big 68++big 32++big 0++big 0x0100000c++big 2++big 100++big 32++big 0++big 0x0100000c++big 0++big 132++big 32++big 0++
  image 0x01000007 3++image 0x0100000c 2++image 0x0100000c 0++[1,2,3]).map fun n => ⟨BitVec.ofNat _ n⟩
def file2 : Slice Std.U8 := .from two (by rw [show two.length = 167 by decide +kernel]; scalar_tac)

/-- The length of the image, and its subtype. -/
def FatDylib : Option (Nat × Option Nat) :=
  match (dylib_slice false (toStr "a") file2 0x0100000c#i32 none).match with
  | .ok (.Ok s) => some (s.val.length,(s.val[8]?).map (·.val))
  | _ => none

end MachoFatCases
