import Std

/-! Packing and occupied-slot predicates used by both the shard replay
and the proofs about the translated production and reference tables. -/
namespace Relr.Dynamic.Shard.Mir

def shard (n h : Nat) := (h >>> 32) &&& (n-1)
def word (off : Nat) (owned : Bool) := off ||| (if owned then 2^31 else 0)

def fastHit (primary secondary length strict : Bool) (off a : Nat) : Bool :=
  primary && secondary && length && (!strict || off &&& (a-1) == 0)

def hit (same strict : Bool) (off a : Nat) (left right : List Nat) : Bool :=
  same && (!strict || off &&& (a-1) == 0) && left == right

end Relr.Dynamic.Shard.Mir
