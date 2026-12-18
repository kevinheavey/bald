import Std

/-! Token spelling, BinOp discriminant, precedence and consumed width.
The standalone parser consumes complete tokens. The Aeneas proof also
checks Rust's lookahead on arbitrary byte slices. -/
namespace Relr.Dynamic.Script

abbrev Rank := Nat × Nat
abbrev ParsedOp := Nat × Nat × Nat

def pairs : List (List Nat × Rank) := [
  ([124,124],11,1), ([38,38],10,2), ([61,61],12,6), ([33,61],13,6),
  ([60,61],16,7), ([62,61],17,7), ([60,60],5,8), ([62,62],6,8)]

def firstPair (xs : List Nat) : List (List Nat × Rank) → Option Rank
  | [] => none
  | (key,r) :: rest => if key.isPrefixOf xs then some r else firstPair xs rest

def single : Nat → Option Rank
  | 124 => some (8,3)
  | 94 => some (9,4)
  | 38 => some (7,5)
  | 60 => some (14,7)
  | 62 => some (15,7)
  | 43 => some (0,9)
  | 45 => some (1,9)
  | 42 => some (2,10)
  | 47 => some (3,10)
  | 37 => some (4,10)
  | _ => none

def operator (s : String) : Option Rank :=
  match s.toList.map Char.toNat with
  | [x] => single x
  | [x,y] => firstPair [x,y] pairs
  | _ => none

def sized (width : Nat) (r : Rank) : ParsedOp := (r.1,r.2,width)

def assignable (b : Nat) := [43,45,42,47,38,124].contains b

def shortOp (discard : Bool) : List Nat → Option ParsedOp
  | [] => none
  | x :: tail =>
    if assignable x && tail.head? == some 61 then none
    else if x == 47 && discard then none
    else (single x).map (sized 1)

def readOp (xs : List Nat) (discard : Bool) : Option ParsedOp :=
  match firstPair xs pairs with
  | some r => some (sized 2 r)
  | none => shortOp discard xs

end Relr.Dynamic.Script
