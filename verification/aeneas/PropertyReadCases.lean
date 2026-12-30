import GnuPropertyMetadata
import PropertyReadData

/-! What Bald reads from the property notes of an object: the first note has IBT, the second SHSTK and a second property. -/
open Aeneas Aeneas.Std Result bald_gnu_property_metadata PropertyReadData
namespace PropertyReadCases

/-- The words that Bald keeps of these bytes. -/
def words (data : List Std.U8) : Option (List (Nat × Nat)) :=
  if h : data.length ≤ Std.Usize.max then
    match (bald_gnu_property_metadata.read worded (Slice.from data h) false false 8#u64 false () false).match with
    | .ok (.Ok (ws,_)) => some (ws.val.map fun w => (w.1.val,w.2.val))
    | _ => none
  else none

/-- Both notes, and both properties of the second. -/
def PropertyReadAll : Option (List (Nat × Nat)) := words example_
/-- Other types of notes with this owner have no properties. -/
def PropertyReadKind : Option Nat := (words (note 1#u8 (property 2#u8 0#u8 1#u8))).map List.length
/-- The value of the only property. -/
def PropertyReadValue : Option (List (Nat × Nat)) := words (note 5#u8 (property 2#u8 0#u8 3#u8))
/-- The second note. -/
def PropertyReadNext : Option Nat := (words example_).map List.length

end PropertyReadCases
