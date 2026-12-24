import EhFrameRead

/-! The FDE encodings of small CIEs. -/
open Aeneas Aeneas.Std Result bald_eh_frame_read bald_eh_frame_read.augmentation
namespace CieReadCases

/-- The encoding that the record after its length and id gives. -/
def read (body : List Std.U8) (scan : AugmentationScan) (small : body.length ≤ 100 := by decide) : Option Nat :=
  match (fde_encoding (.from (List.replicate 8 0#u8 ++ body) (by simp; scalar_tac)) 8#usize scan).match with
  | .ok (.Ok e) => some e.val
  | _ => none

/-- A version 4 `zR` record. -/
def X92 := read [4#u8,122#u8,82#u8,0#u8,8#u8,0#u8,1#u8,120#u8,16#u8,1#u8,27#u8] .All

/-- The least data alignment takes ten bytes. -/
def CieAlign := read [3#u8,122#u8,82#u8,0#u8,1#u8,128#u8,128#u8,128#u8,128#u8,128#u8,128#u8,128#u8,128#u8,128#u8,127#u8,16#u8,1#u8,27#u8] .All

/-- A version 3 register takes two bytes. -/
def CieRegister := read [3#u8,122#u8,82#u8,0#u8,1#u8,120#u8,144#u8,1#u8,1#u8,27#u8] .All

/-- A four-byte personality comes before the encoding. -/
def CiePersonality := read [1#u8,122#u8,80#u8,82#u8,0#u8,1#u8,120#u8,16#u8,6#u8,155#u8,0#u8,0#u8,0#u8,0#u8,27#u8] .All

/-- LLD does not read what follows the first encoding. -/
def CieFirst := read [1#u8,82#u8,88#u8,0#u8,1#u8,120#u8,16#u8,27#u8] .UntilFirstR

end CieReadCases
