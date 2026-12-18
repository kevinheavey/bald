import Std

-- Allocation contract checked against Aeneas and production traces.
namespace LinkAllocation.Mir

def bound := 2 ^ 64
def limit := 64
def sliver := 16

structure Room where
  size : Nat
  start : Nat
  deriving DecidableEq, Repr

structure Request where
  size : Nat
  alignment : Nat
  deriving DecidableEq, Repr

def Request.a (q : Request) := max q.alignment 1

def power (a : Nat) := decide (a = 2 ^ Nat.log2 a ∧ Nat.log2 a < 64)

def padding (start a : Nat) :=
  if power a then ((bound - start) % bound) &&& (a - 1)
  else if start % a = 0 then 0 else a - start % a

structure Cut where
  source : Room
  base : Nat
  tail : Room
  deriving DecidableEq, Repr

def split (r : Room) (n p : Nat) : Option Cut :=
  if r.size < n then none
  else if r.size - n < p then none
  else some ⟨r,r.start + p,⟨r.size - n - p,r.start + p + n⟩⟩

def place (q : Request) (r : Room) : Option Cut :=
  if r.size < q.size then none else split r q.size (padding r.start q.a)

def retain (r : Room) := decide (r.size ≥ sliver)
def invalidate (r : Room) (q : Request) := decide (r.size ≥ q.size)
def eligible (r : Room) (q : Request) := decide (q.size ≤ r.size)
def bypass (bytes : Bool) (n : Nat) := bytes || decide (n = 0)

structure Cursor where
  next : Nat
  stop : Nat
  deriving DecidableEq, Repr

def aligned (x a : Nat) : Option Nat :=
  if power a then
    let y := x + (a - 1)
    if y < bound then some (y &&& ((bound - 1) ^^^ (a - 1))) else none
  else if x = 0 then some 0
  else
    let y := x - 1 - (x - 1) % a + a
    if y < bound then some y else none

def advance (atAddr : Option Nat) (n : Nat) (c : Cursor) : Option Nat × Cursor :=
  match atAddr with
  | none => (none,c)
  | some p =>
    if p + n < bound ∧ p + n ≤ c.stop then (some p,⟨p + n,c.stop⟩)
    else (none,c)

def append (c : Cursor) (q : Request) := advance (aligned c.next q.a) q.size c

end LinkAllocation.Mir
