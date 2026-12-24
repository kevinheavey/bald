import LibraryTarget

/-! Judge a few small files. -/
open Aeneas Aeneas.Std Result
open bald_library_target
namespace LibraryTargetCases

def slice (bs : List Std.U8) : Slice Std.U8 := Slice.from (bs.take 1000) (by rw [List.length_take]; scalar_tac)

def fixed (n : Std.Usize) (bs : List Std.U8) : Array Std.U8 n :=
  Array.make n ((bs ++ List.replicate n.val 0#u8).take n.val) (by simp)

def piece (n : Std.Usize) (b : List Std.U8) (at_ : Nat) : Option (Array Std.U8 n) :=
  if at_ + n.val ≤ b.length then some (fixed n (b.drop at_)) else none

/-- A file in memory. -/
def file : Library (List Std.U8) where
  head b at_ := ok (piece 20#usize b at_.val,b)
  header b at_ := ok (piece 60#usize b at_.val,b)
  text b := ok (some (alloc.vec.Vec.from (b.take 1000) (by rw [List.length_take]; scalar_tac)),b)

def judge (text : String) : Option (Option Bool) :=
  let b := text.toList.map fun c => (⟨BitVec.ofNat 8 c.toNat⟩ : Std.U8)
  match (suits file (Array.make 4#usize [2#u8,1#u8,62#u8,0#u8]) (toStr "elf64-x86-64") (toStr "elf64-x86-64") (fixed 20#usize b) b).match with
  | .ok (r,_) => some r
  | _ => none

def member (title : String) (size : String) : String :=
  title ++ String.ofList (List.replicate (48-title.length) ' ') ++ size ++ String.ofList (List.replicate (10-size.length) ' ') ++ "`\n"

/-- An object for i386 behind an index with an odd size. -/
def TargetPad := judge ("!<arch>\n" ++ member "/" "3" ++ "abc\n" ++ member "m.o/" "20" ++ "\x7fELF\x02\x01" ++
  String.ofList (List.replicate 12 '\x00') ++ "\x03\x00")
def TargetQuote := judge "OUTPUT_FORMAT(\"elf32-i386\")"
def TargetSecond := judge "OUTPUT_FORMAT(elf64-x86-64) OUTPUT_FORMAT(elf32-i386)"
/-- A machine field that differs in its second byte. -/
def TargetField := judge ("\x7fELF\x02\x01" ++ String.ofList (List.replicate 12 '\x00') ++ "\x3e\x01")

end LibraryTargetCases
