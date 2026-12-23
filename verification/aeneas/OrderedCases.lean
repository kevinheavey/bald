import PeIncrOrderedState

/-! Observations of one saved row, whose key is `k` and whose section is `.tls`, with up to two definitions. -/
open Aeneas Aeneas.Std Result bald_pe_incr_ordered_state
namespace OrderedCases

def bytes (l : List Std.U8) (h : l.length ≤ Std.Usize.max := by first | (simp; done) | (simp; scalar_tac)) : alloc.vec.Vec Std.U8 := .from l h

def row (alignment : Std.U32) (len : Std.U64) (second : Std.U128) : Row OrderedDefinitions :=
  { owner := 1#u32, ordinal := 2#u32, output := 3#u32, alignment, offset := 18446744073709551600#u64, len, key := bytes [107#u8],
    «name» := bytes [46#u8,116#u8,108#u8,115#u8], definitions := .from [(5#u128,6#u32),(second,7#u32)] (by simp; scalar_tac) }

/-- How many rows the reader returns for one encoded row and some more bytes. -/
def read (r : Row OrderedDefinitions) (id : OrderedGroup) (more : List Std.U8) : Option (Option Nat) :=
  match (encode_row r (bytes [1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8])).match with
  | .ok v =>
    if h : (v.val ++ more).length ≤ Std.Usize.max then
      match (decode_rows (alloc.vec.Vec.from (v.val ++ more) h).slice id).match with
      | .ok o => some (o.map (·.val.length))
      | _ => none
    else none
  | _ => none

def OrderedAlign := read (row 16384#u32 15#u64 8#u128) .Tls []
def OrderedSum := read (row 8192#u32 16#u64 8#u128) .Tls []
def OrderedTwice := read (row 8192#u32 15#u64 5#u128) .Tls []
def OrderedKind := read (row 8192#u32 15#u64 8#u128) .Callbacks []
def OrderedEnd := read (row 8192#u32 15#u64 8#u128) .Tls [0#u8]
/-- A row without definitions is 61 bytes long. -/
def OrderedCount := read { row 8192#u32 15#u64 8#u128 with definitions := alloc.vec.Vec.new _ } .Tls []
/-- The first words of an encoded row. -/
def OrderedField : Option (List Nat) :=
  match (encode_row (row 8192#u32 15#u64 8#u128) (alloc.vec.Vec.new _)).match with
  | .ok v => some ((v.val.take 8).map (·.val))
  | _ => none

end OrderedCases
