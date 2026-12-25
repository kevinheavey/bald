-- Placement contract checked against production code in verification/aeneas.
import DynPlace
namespace Relr.Dynamic.Place.Script.Mir

/-- The rounds that every script gets. Rust allows more to a script with many assignments. -/
def passes := 32
def shortTable (lld implicitHeaders : Bool) (headers needed : Nat) :=
  lld && implicitHeaders && decide (headers < needed)
def headerFloor (short : Bool) (needed prior : Nat) :=
  if short then needed else prior

def same (count sections symbols owners common counters : Bool) :=
  (if count then (if sections then (if symbols then (if owners then (if common then counters else false) else false) else false) else false) else false)
def covers (equal floorSet below : Bool) :=
  (if equal then true else (if floorSet then below else false))
def done (short dropSame declSame relroSame extrasFit snapshot declared loadsFit : Bool) :=
  (if short then false else (if dropSame then (if declSame then (if relroSame then (if extrasFit then (if snapshot then (if declared then true else loadsFit) else false) else false) else false) else false) else false))
def bump (floor request actual : Nat) (old : Option Nat) :=
  (if old == some actual then (if actual != request then max (max floor request) actual else floor) else floor)
def legal (lld : Bool) (a : Nat) := (if lld then (if a != 0 then (if valid a then true else false) else true) else true)
def align (x a : Nat) := (if a ≤ 1 then x else (((x + (a-1))%bound)/a*a)%bound)

def bit (x : Bool) := if x then 1 else 0
def binary (lld : Bool) (x y : Nat) : Nat → Option Nat
  | 0 => some ((x+y)%bound) -- Add
  | 1 => some ((x+bound-y)%bound) -- Sub
  | 2 => some ((x*y)%bound) -- Mul
  | 3 => (if y == 0 then none else (if lld then some (x / y) else some ((BitVec.ofNat 64 x).sdiv (BitVec.ofNat 64 y)).toNat)) -- Div
  | 4 => (if y == 0 then none else (if lld then some (x % y) else some ((BitVec.ofNat 64 x).srem (BitVec.ofNat 64 y)).toNat)) -- Mod
  | 5 => some ((x <<< (y%64))%bound) -- Shl
  | 6 => some (x >>> (y%64)) -- Shr
  | 7 => some (x &&& y) -- And
  | 8 => some (x ||| y) -- Or
  | 9 => some (x ^^^ y) -- Xor
  | 10 => (if x != 0 then some (bit (y != 0)) else some 0) -- AndAnd
  | 11 => (if x != 0 then some 1 else some (bit (y != 0))) -- OrOr
  | 12 => some (bit (decide (x = y))) -- Eq
  | 13 => some (bit (decide (x ≠ y))) -- Ne
  | 14 => some (bit (decide (x < y))) -- Lt
  | 15 => some (bit (decide (x > y))) -- Gt
  | 16 => some (bit (decide (x ≤ y))) -- Le
  | 17 => some (bit (decide (x ≥ y))) -- Ge
  | _ => none

end Relr.Dynamic.Place.Script.Mir
