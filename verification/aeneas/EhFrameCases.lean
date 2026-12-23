import EhFrameRead

/-! One item from each of four short sections. -/
open Aeneas Aeneas.Std Result bald_eh_frame_read
namespace EhFrameCases

def section_ (bs : List Std.U8) (h : bs.length ≤ 30 := by decide) : Slice Std.U8 :=
  .from bs (by have := Std.Usize.max_def; scalar_tac)

/-- The end of the item, and the id of a record. -/
def first (bs : List Std.U8) (big : Bool) (at_ : Std.Usize := 0#usize) (h : bs.length ≤ 30 := by decide) : Option (Nat × Option Nat) :=
  match (Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next ⟨section_ bs h,at_,false,big⟩).match with
  | .ok (some (.Ok (.Record r)),s) => some (s.offset.val,some r.id.val)
  | .ok (some (.Ok (.Terminator _)),s) => some (s.offset.val,none)
  | _ => none

def DRV5 := first [0#u8,0#u8,0#u8,0#u8,5#u8,0#u8,0#u8,0#u8,1#u8,2#u8,0#u8,0#u8,9#u8,7#u8] false (at_ := 4#usize)
def EhFrameWide := first [255#u8,255#u8,255#u8,255#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,8#u8,
  0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,2#u8] true
def EhFrameShort := first [3#u8,0#u8,0#u8,0#u8,1#u8,2#u8,0#u8,0#u8] false
def EhFrameZero := first [0#u8,0#u8,0#u8,0#u8,1#u8] false

/-- What follows the id of a second record. -/
def EhFrameBody : List Nat :=
  match (do
    let (item,_) ← Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next
      ⟨section_ [0#u8,0#u8,0#u8,0#u8,5#u8,0#u8,0#u8,0#u8,1#u8,2#u8,0#u8,0#u8,9#u8,7#u8],4#usize,false,false⟩
    match item with
    | some (.Ok (.Record r)) => Record.body r
    | _ => fail .panic).match with
  | .ok s => s.val.map UScalar.val
  | _ => []

end EhFrameCases
