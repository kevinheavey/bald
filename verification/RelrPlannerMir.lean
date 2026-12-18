-- Planner contract shared by the history proof and Aeneas.
import RelrHistory

namespace Relr.Planner

structure Range where
  start : Nat
  size : Nat
  code : Bool
  deriving Repr

structure Old where
  present : Bool
  ranges : List Range

structure Span where
  first : Nat
  last : Nat
  deriving Repr, Inhabited

def occupied (r : Range) : Option Span :=
  if r.size < 1 then none else some ⟨r.start, min (2^64 - 1) (r.start + (r.size - 1))⟩

def merge (c : Span) : List Span → List Span
  | [] => [c]
  | x :: xs =>
    if x.first - 1 > c.last then c :: merge x xs
    else merge ⟨c.first, max c.last x.last⟩ xs

def search (a : Nat) : Nat → List Span → Bool
  | 0, _ => false
  | n + 1, ss =>
    if 1 < ss.length then
      let k := ss.length / 2
      if (ss[k]!).first ≤ a then search a n (ss.drop k)
      else search a n (ss.take (ss.length - k))
    else ss.head?.any (fun s => decide (s.last ≥ a))

def contains (ss : List Span) (a : Nat) : Bool :=
  ss.head?.any (fun s => decide (s.first ≤ a)) && search a ss.length ss

def compact : List Span → List Span
  | [] => []
  | c :: xs => merge c xs

def ranges (o : Old) := if o.present then [] else o.ranges

def inputSpans (os : List Old) : List Span :=
  (os.foldr (fun o acc => ranges o ++ acc) []).filterMap occupied

-- The retirement theorem allows any first-key-sorted permutation.
def index (os : List Old) : List Span :=
  compact ((inputSpans os).mergeSort (fun x y => decide (x.first ≤ y.first)))

def dynamic (address addend : Nat) : History.Record :=
  ⟨address, addend, true, 0⟩

end Relr.Planner
