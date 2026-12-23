import LayoutAssignSymbols

/-! Four records in chunks of two positions, listed as 3, 1, 0, 2. Record 1 was skipped, and 0 and 3 are local. -/
open Aeneas Aeneas.Std Result
open bald_layout_assign_symbols
namespace SymbolRunsCases

private def table : SymbolChunks Nat Unit :=
  ⟨(Array.make 4#usize [some 0,none,some 2,some 3]).to_slice,(Array.make 4#usize [3#usize,1#usize,0#usize,2#usize]).to_slice,()⟩

private def loc : core.ops.function.Fn Unit Nat Bool :=
  let once : core.ops.function.FnOnce Unit Nat Bool := ⟨fun _ n => ok (n == 0 || n == 3)⟩
  { FnMutInst := { FnOnceInst := once, call_mut := fun _ n => ok (n == 0 || n == 3,()) }, call := fun _ n => ok (n == 0 || n == 3) }

private def copies : core.marker.Copy Nat := { cloneInst := { clone := ok, clone_from := fun _ x => ok x } }

private def value {α β} (r : Result α) (f : α → β) : Option β :=
  match r.match with
  | .ok a => some (f a)
  | _ => none

/-- The first local record of the second chunk. -/
def MEM2 : Option Nat := value (SymbolChunks.take copies loc table 2#usize 4#usize false true) (·.1)

/-- The counts of both chunks. -/
def RunCount : Option (List Nat) :=
  value (do let (a,b) ← SymbolChunks.count 2#usize copies loc table 0#usize; let (c,d) ← SymbolChunks.count 2#usize copies loc table 1#usize; ok [a,b,c,d])
    (·.map UScalar.val)

/-- Where the runs of two chunks start. -/
def RunStarts : Option (List Nat) :=
  value (symbol_starts (Array.make 2#usize [(1#usize,1#usize),(2#usize,1#usize)]).to_slice) (·.val.map UScalar.val)

end SymbolRunsCases
