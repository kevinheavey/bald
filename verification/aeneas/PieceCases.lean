import Pieces

/-! The selected piece and pool are both at nonzero indices. Two
fragments share an output target. A missing base is not address zero. -/
open Aeneas Aeneas.Std Result pieces alloc.vec
namespace Wasm.PieceCases

abbrev offsets := Vec (Std.U64 × Std.U64)
def original : offsets := .from [(0#u64,18#u64),(3#u64,7#u64),(9#u64,18#u64)]
  (by simp only [List.length_cons,List.length_nil]; scalar_tac)
def other : offsets := .from [(0#u64,0#u64)] (by simp only [List.length_cons,List.length_nil]; scalar_tac)
def table : Vec Pieces := .from [⟨0#usize,other,12#u64⟩,⟨1#usize,original,12#u64⟩]
  (by simp only [List.length_cons,List.length_nil]; scalar_tac)
def pools (b : Option Std.U64) : Vec Pool :=
  .from [⟨"",.new _,some 1000#u64⟩,⟨"",.new _,b⟩]
    (by simp only [List.length_cons,List.length_nil]; scalar_tac)
def place (q : Std.U64) (b := some 100#u64) : Option (Option Nat) :=
  let strings : Strings := ⟨pools b,⟨(3#usize,4#usize),1#usize⟩,table⟩
  match (strings.address (3#usize,4#usize) q).match with
  | .ok addr => some (addr.map UScalar.val)
  | _ => none

def PieceEdge := place 12#u64
def PieceKey := place 9#u64
def PiecePrev := place 10#u64
def PieceDelta := place 4#u64
def PiecePool := place 4#u64
def PieceTarget := place 4#u64
def PieceSlot := place 4#u64
def PieceMissing := place 4#u64 none

end Wasm.PieceCases
