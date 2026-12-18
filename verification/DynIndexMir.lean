-- GNU hash and table specification used by the Aeneas proofs.
import RelrCodec

namespace Relr.Dynamic.Index.Mir

abbrev Byte := BitVec 8
def seed := 5381
def one (h : Nat) (b : Byte) := ((((h * 33)%2^32) + b.toNat)%2^32)
def four (h : Nat) (a b c d : Byte) := ((((h * 1185921)%2^32) + ((((a.toNat * 33) + b.toNat) * 1089) + ((c.toNat * 33) + d.toNat)))%2^32)
def hasZero (a b c d : Byte) :=
  let w := d ++ c ++ b ++ a
  ((((w - 16843009) &&& (~~~w)) &&& 2155905152) != 0)

def tail (h : Nat) : List Byte → Nat
  | [] => h
  | b::bs => if b == 0 then h else tail (one h b) bs

def blocks (h : Nat) : List Byte → Nat
  | a::b::c::d::xs =>
    if hasZero a b c d then tail h [a,b,c,d] else blocks (four h a b c d) xs
  | xs => tail h xs

def direct (h : Nat) : List Byte → Nat
  | a::b::c::d::xs => direct (four h a b c d) xs
  | xs => xs.foldl one h

def cstr (xs : List Byte) :=
  if xs.isEmpty then seed else if (xs.length < 16) then tail seed xs else
  let part := xs.take 16
  let h := tail seed part
  if part.contains 0 then h else blocks h (xs.drop 16)

structure Shape where
  first : Nat
  buckets : Nat
  words : Nat
  bits : Nat

def shape (first n bits : Nat) : Shape :=
  let w := (((n * 12) / bits) + 1)
  ⟨first,max (n / 4) 1,if n == 0 || w == 1 then 1 else min (2^((w-1).log2+1)) (2^30),bits⟩

structure State where
  prev : Option Nat
  bloom : Nat → Nat
  head : Nat → Nat
  chain : Nat → Nat

def blank : State := ⟨none,fun _ => 0,fun _ => 0,fun _ => 0⟩

def bucketOf (s : Shape) (h : Nat) := (h % s.buckets)
def wordOf (s : Shape) (h : Nat) := ((h / s.bits) &&& (s.words - 1))
def bitA (s : Shape) (h : Nat) := (h % s.bits)
def bitB (s : Shape) (h : Nat) := ((h >>> 26) % s.bits)
def mark (c : Nat → Nat) (k : Nat) : Nat → Nat :=
  fun i => if k != 0 && i == k-1 then c i ||| 1 else c i

def descends (v : State) (bucket : Nat) := v.prev.any fun p => decide (p > bucket)

def advance (s : Shape) (k : Nat) (v : State) (h : Nat) : State :=
  let bucket := bucketOf s h
  let fresh := v.prev != some bucket
  let c := if fresh then mark v.chain k else v.chain
  let bloom := fun i => if i == wordOf s h then
    v.bloom i ||| (1 <<< (h % s.bits)) ||| (1 <<< ((h >>> 26) % s.bits)) else v.bloom i
  let head := fun i => if fresh && i == bucket then (s.first + k) else v.head i
  ⟨some bucket,bloom,head,fun i => if i == k then (h &&& (2^32-2)) else c i⟩

def run (s : Shape) (k : Nat) (v : State) : List Nat → Option State
  | [] => some {v with chain := mark v.chain k}
  | h::hs =>
    if descends v (bucketOf s h) then none else run s (k+1) (advance s k v h) hs

def wire (s : Shape) (n : Nat) (v : State) :=
  serialize 4 false [s.buckets,s.first,s.words,26] ++
  serialize (s.bits/8) false ((List.range s.words).map v.bloom) ++
  serialize 4 false ((List.range s.buckets).map v.head) ++
  serialize 4 false ((List.range n).map v.chain)

end Relr.Dynamic.Index.Mir
