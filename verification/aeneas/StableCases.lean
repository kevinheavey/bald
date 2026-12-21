import Counting

/-! Tie in a displaced bucket, with deliberately scrambled offsets.
An already ordered input checks the initial range independently. -/
open Aeneas Aeneas.Std Result counting
namespace Wasm.StableCases

abbrev Rows := Slice (Std.U8 × Std.Usize)
def test (rows : Rows) : Option (List Nat) :=
  match (counting_order rows).match with
  | .ok v => some (v.val.map UScalar.val)
  | _ => none

def moved := test (.from [(2#u8,9#usize),(0#u8,9#usize),(2#u8,0#usize),(1#u8,8#usize)] (by scalar_tac))
def RankSeed := test (.from [(0#u8,8#usize),(0#u8,2#usize),(4#u8,0#usize)] (by scalar_tac))
def RankKey := moved
def RankWhen := moved
def RankBucket := moved
def RankCount := moved
def RankPrefix := moved
def RankTotal := moved
def RankSlot := moved
def RankStore := moved
def RankId := moved
def RankAdvance := moved
def lastBin := test (.from [(4#u8,9#usize),(4#u8,0#usize),(0#u8,3#usize),
  (3#u8,2#usize),(2#u8,1#usize),(1#u8,4#usize)] (by scalar_tac))
def empty := test (.from [] (by simp))

end Wasm.StableCases
