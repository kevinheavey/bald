import IpltTable

/-! Observations of a table with two targets, one of them added twice. -/
open Aeneas Aeneas.Std Result bald_iplt_table
namespace IpltSlotsCases

def empty : IpltTable := ⟨⟨[]⟩,alloc.vec.Vec.new _,⟨[]⟩,⟨[]⟩⟩
def a : bald_got_key.GotTarget := .Global 7#u32
def b : bald_got_key.GotTarget := .Local 1#u32 7#u32

def same : bald_got_key.GotTarget → bald_got_key.GotTarget → Bool
  | .Global x, .Global y => x.val == y.val
  | .Local f x, .Local g y => f.val == g.val && x.val == y.val
  | _, _ => false

/-- The slots of these targets, once each has been added. -/
def slots (targets : List bald_got_key.GotTarget) : List Nat :=
  match (targets.foldlM (fun t k => do let (_,t) ← IpltTable.try_add t k; ok t) empty).match with
  | .ok t => targets.map fun k => ((t.slots.entries.find? fun e => same k e.1).map (·.2.val)).getD 99
  | _ => []

def IpltSlotsNumber := slots [a,b,a]

end IpltSlotsCases
