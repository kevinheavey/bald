import RelrAuthPatch
import RelrAuthTable
import RelrAuthPlan

/-! A six-word image with arbitrary contents in the two gaps and the two
reservation slots. The table overwrites only the reserved slots. Repeating
the same data patch counts twice but changes the bytes only once. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.AuthSites
open auth

structure Image where
  left : Std.U64
  dataWord : Std.U64
  middle : Std.U64
  gotWord : Std.U64
  literal : Std.U64
  bitmap : Std.U64

def Image.contents (a : Image) (big : Bool) : List Std.U8 :=
  payload big [a.left,a.dataWord,a.middle,a.gotWord,a.literal,a.bitmap]

def Image.reserved (a : Image) (d g : Bool) : Image :=
  { a with literal := if d then 4096#u64 else if g then 4112#u64 else a.literal
           bitmap := if d && g then 5#u64 else a.bitmap }

def Image.withData (a : Image) (v : Std.I64) : Image :=
  { a with dataWord := finalWord a.dataWord v }

def Image.withGot (a : Image) (v : Std.I64) : Image :=
  { a with gotWord := finalWord a.gotWord v }

theorem imageSize (a : Image) (big : Bool) : (a.contents big).length = 48 := by
  simp [Image.contents, payload]

theorem takeBlock (a : Block) (n : Nat) (h : 8 ≤ n) : a.val.take n = a.val :=
  List.take_of_length_le (by simpa using h)
theorem dropBlock (a : Block) (n : Nat) (h : 8 ≤ n) : a.val.drop n = [] :=
  List.drop_eq_nil_of_le (by simpa using h)

theorem gotBlock (a : Image) (big : Bool) :
    ((a.contents big).drop 24).take 8 = (wire big a.gotWord).val := by
  simp (disch := decide) [Image.contents, payload, List.take_append, List.drop_append, takeBlock, dropBlock]

theorem reservedImage (a : Image) (big d g : Bool) :
    (a.contents big).setSlice! 32 (payload big (stream true d g)) =
      (a.reserved d g).contents big := by
  cases d <;> cases g <;>
    simp (disch := decide) [Image.contents, Image.reserved, stream, location, payload, List.setSlice!,
      List.take_append, List.drop_append, takeBlock, dropBlock]

theorem dataImage (s : Slice Std.U8) (a : Image) (v : Std.I64) (big : Bool)
    (image : s.val = a.contents big) :
    changeAt s 8 a.dataWord v big = (a.withData v).contents big := by
  cases h : fits v <;>
    simp (disch := decide) [changeAt, image, h, Image.contents, Image.withData, finalWord, payload,
      List.setSlice!, List.take_append, List.drop_append, takeBlock, dropBlock]

theorem again (s : Slice Std.U8) (a : Image) (v : Std.I64) (big : Bool)
    (image : s.val = (a.withData v).contents big) :
    changeAt s 8 a.dataWord v big = (a.withData v).contents big := by
  cases h : fits v <;>
    simp (disch := decide) [changeAt, image, h, Image.contents, Image.withData, finalWord, payload,
      List.setSlice!, List.take_append, List.drop_append, takeBlock, dropBlock]

theorem gotImage (s : Slice Std.U8) (a : Image) (u : Std.I64) (big : Bool)
    (image : s.val = a.contents big) :
    changeAt s 24 a.gotWord u big = (a.withGot u).contents big := by
  cases h : fits u <;>
    simp (disch := decide) [changeAt, image, h, Image.contents, Image.withGot, finalWord, payload,
      List.setSlice!, List.take_append, List.drop_append, takeBlock, dropBlock]

#print axioms reservedImage
#print axioms gotImage
end Relr.Extracted.AuthSites
