import MachoTbdPolicy

/-! Follow the libraries that a small stub passes on. -/
open Aeneas Aeneas.Std Result
open bald_macho_tbd_policy
namespace TbdGraphCases

/-- The file also describes the libraries `b` and `d`. -/
def find (s : Str) : Result (Option Std.Usize) := ok (if s.val = [98#u8] then some 0#usize else if s.val = [100#u8] then some 1#usize else none)
def finder : core.ops.function.Fn Unit Str (Option Std.Usize) := { FnMutInst := { FnOnceInst := { call_once := fun _ => find }, call_mut := fun _ s => do let o ← find s; ok (o,()) }, call := fun _ => find }

/-- `b` passes on `c` and the first library, `r`. `d` passes on `e`. -/
def edges : Slice String := .from ["c","r","e"] (by simp; scalar_tac)
def ranges : Slice (core.ops.range.Range Std.Usize) := .from [⟨0#usize,2#usize⟩,⟨2#usize,3#usize⟩] (by simp; scalar_tac)
def pending : alloc.vec.Vec String := ⟨.from ["b"] (by simp; scalar_tac)⟩

/-- `r` passes on `b`, and nobody `d`. -/
def TbdRoot : Option (List Nat × List String) :=
  match (graph.reachable finder (toStr "r") 2#usize () edges ranges pending).match with
  | .ok ((kept,external),_) => some (kept.val.map (·.val),external.val)
  | _ => none
end TbdGraphCases
