import InputFileName

/-! Spell names that are not text, or begin with a zero byte, and read them back. -/
open Aeneas Aeneas.Std Result bald_input_file_name
namespace PathSpellingCases

def slice (bs : List Std.U8) : Slice Std.U8 := .from (bs.take 8) (by have := List.length_take_le 8 bs; scalar_tac)

def bytes (t : String) : List Std.U8 := t.toByteArray.data.toList.map fun b => ⟨b.toBitVec⟩

def text (bs : List Std.U8) : Result (List Std.U8) := do
  let r ← encode (slice bs)
  match r with
  | .Borrowed s => ok (Slice.val s)
  | .Owned t => ok (bytes t)

/-- The bytes read from the spelling of a name. -/
def back (bs : List Std.U8) : Option (List Nat) :=
  let run : Result (List Std.U8) := do
    let t ← text bs
    let r ← decode (slice t)
    match r with
    | .Borrowed s => ok s.val
    | .Owned v => ok v.val
  match run.match with
  | .ok bs => some (bs.map (·.val))
  | _ => none

def NameHigh := back [0xfa#u8]
def NameLow := back [0xaf#u8]
def NameZero := back [0#u8,102#u8,102#u8]

end PathSpellingCases
