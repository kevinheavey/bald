import MergeRadix

/-! Two fragments ending exactly at a window, and three with the last just past the second block. -/
open Aeneas Aeneas.Std Result bald_merge_radix
namespace RadixSlotsCases

def build (compact : Bool) : Result OrderedRadix := do
  let r ← OrderedRadix.new compact 3#usize
  let r ← OrderedRadix.push r 0#u32 0#u32
  let r ← OrderedRadix.push r 1#u32 64#u32
  let r ← OrderedRadix.push r 2#u32 16385#u32
  OrderedRadix.complete r 2#u32 16385#u32

def short : Result OrderedRadix := do
  let r ← OrderedRadix.new true 2#usize
  let r ← OrderedRadix.push r 0#u32 0#u32
  let r ← OrderedRadix.push r 1#u32 64#u32
  OrderedRadix.complete r 1#u32 64#u32

def slot (r : OrderedRadix) (i : Nat) : Option Nat :=
  if r.compact then do
    let c ← r.coarse.val[i / 256]?
    let d ← r.fine.val[i]?
    pure (c.val + d.val)
  else (r.wide.val[i]?).map (·.val)

def slots (r : Result OrderedRadix) (windows : List Nat) : List (Option Nat) :=
  match r.match with
  | .ok r => windows.map (slot r)
  | _ => []

def RadixEdge := slots (build false) [0,1,255,256]
def RadixLast := slots short [0,1]
def RadixBase := slots (build true) [0,1,255,256]

end RadixSlotsCases
