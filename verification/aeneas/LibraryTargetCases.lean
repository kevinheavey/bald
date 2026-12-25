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

def some_bytes (bs : List Std.U8) : alloc.vec.Vec Std.U8 := alloc.vec.Vec.from (bs.take 1000) (by rw [List.length_take]; scalar_tac)

/-- A file in memory and the one next to it. -/
def file : Library (List Std.U8 × List Std.U8) where
  head f at_ := ok (piece 20#usize f.1 at_.val,f)
  header f at_ := ok (piece 60#usize f.1 at_.val,f)
  bytes f at_ size := ok (if at_.val + size.val ≤ f.1.length then some (some_bytes ((f.1.drop at_.val).take size.val)) else none,f)
  text f := ok (some (some_bytes f.1),f)
  beside f _ := ok (some (f.2,[]),f)

def raw (text : String) : List Std.U8 := text.toList.map fun c => ⟨BitVec.ofNat 8 c.toNat⟩

def judge (text : String) (other : String := "") : Option Bool :=
  match (suits file (Array.make 4#usize [2#u8,1#u8,62#u8,0#u8]) (toStr "elf64-x86-64") (toStr "elf64-x86-64") (fixed 20#usize (raw text))
      (raw text,raw other)).match with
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

def i386 : String := "\x7fELF\x02\x01" ++ String.ofList (List.replicate 12 '\x00') ++ "\x03\x00"
/-- The first member of a thin archive is a file, or in an archive behind its index. -/
def TargetThin := judge ("!<thin>\n" ++ member "m.o/" "20") i386
def TargetNested := judge ("!<thin>\n" ++ member "//" "5" ++ "x.a/\n\n" ++ member "/0:72" "20")
  ("!<arch>\n" ++ member "/" "3" ++ "abc\n" ++ member "m.o/" "20" ++ i386)

/-- A file without 20 bytes is for a later stage to refuse. -/
def TargetUnread : Option Bool :=
  match (takes file (Array.make 4#usize [2#u8,1#u8,62#u8,0#u8]) (toStr "elf64-x86-64") (toStr "elf64-x86-64") .Unread).match with
  | .ok (r,_) => some r
  | _ => none

end LibraryTargetCases
