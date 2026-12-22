import LinkAr

/-! Sorted BSD archive maps put rows in bytewise name order. Their
string table can still follow the original order of the members. -/
namespace LinkReference.Bsd
open LinkObjects Relr.Elf Relr.Elf.Objects

inductive Order where
  | physical
  | sorted
  deriving DecidableEq

def indexKind (name : ByteArray) : Option (Order × Bool) :=
  if name.data == "__.SYMDEF".toUTF8.data then some (.physical,false)
  else if name.data == "__.SYMDEF_64".toUTF8.data then some (.physical,true)
  else if name.data == "__.SYMDEF SORTED".toUTF8.data then some (.sorted,false)
  else if name.data == "__.SYMDEF_64 SORTED".toUTF8.data then some (.sorted,true)
  else none

structure Pair where
  start : Nat
  name : List Nat
  offset : Nat

def Pair.entry (p : Pair) : Ar.Entry := ⟨p.offset,key p.name⟩

def pairAt (b : ByteArray) (w strings stop i : Nat) : ResultOf Pair := do
  let pos := w+i*(2*w)
  let first := strings + number b pos w
  need (first < stop) "bad BSD ranlib name offset"
  let name ← stringAt b first stop
  need (!name.isEmpty) "empty BSD archive symbol"
  return ⟨first,name,number b (pos+w) w⟩

/-- Sorting the string spans independently detects overlaps, missing
strings and offsets into the middle of another name. -/
def covers (stop : Nat) : Nat → List Pair → Bool
  | p, [] => p == stop
  | p, r::rs => r.start == p && covers stop (p+r.name.length+1) rs

def sortedPairs (b : ByteArray) (w strings stop count : Nat) : ResultOf (List Ar.Entry) := do
  let rows ← (List.range count).mapM (pairAt b w strings stop)
  let names := rows.map Pair.name
  need (names == names.mergeSort (fun a b => decide (a ≤ b))) "unsorted BSD archive index"
  need (covers stop strings (rows.mergeSort fun x y => x.start ≤ y.start))
    "bad BSD archive string offsets"
  return rows.map Pair.entry

/-- A stable sort by the internal name key compares every provider of
the same spelling in physical order, including repeated weak symbols. -/
def canonical (order : Order) (es : List Ar.Entry) :=
  match order with
  | .physical => es
  | .sorted => es.mergeSort fun a b => a.name ≤ b.name

end LinkReference.Bsd
